import Order.ListHessian

/-! The rank expansion is linear in the correction. Subtraction at the
Taylor term requires differentiability at zero, even when a trial
displacement puts the list outside the separated region. -/
noncomputable section
open LJ hiding phi
open Finset
namespace Orient.Vib.Mod
open Concrete

variable {η L H : ℝ} {U W : Correction} {a : Params} {x : ℝ}

lemma regular_sub (h : Regular η L U) (g : Regular η H W) :
    Regular η (max L H) (U-W) := by
  refine ⟨fun p => by simp [h.1,g.1],fun X sep f => ?_,?_⟩
  · simp only [Pi.sub_apply,h.2.1 X sep f,g.2.1 X sep f]
  intro p hp k z σ sep
  have u := h.2.2 p (fun q eq => (le_max_left _ _).trans (hp q eq)) k z σ sep
  have v := g.2.2 p (fun q eq => (le_max_right _ _).trans (hp q eq)) k z σ sep
  exact u.sub v

lemma site_sub {D E : ℝ} (h : PlaneNorm η U D) (g : PlaneNorm η W E) (hd : 0 ≤ D)
    (he : 0 ≤ E) (hb : 0 ≤ listRadius a) (hx : η < x) :
    site a (U-W) x = site a U x-site a W x := by
  have t := (terms_sum hb h hd hx).1
  have u := (terms_sum hb g he hx).1
  change _ = ∑' i, terms a U x i - ∑' i, terms a W x i
  rw [← t.tsum_sub u]
  exact tsum_congr fun _ => phi_sub ..

lemma remainder_sub {M : ℕ} (m : Margin a x) (h : Regular a.η L U) (g : Regular a.η H W)
    (k : ℕ) (i : Sites M) (u : Field M) :
    remainder a (U-W) x k (relative i u) =
      remainder a U x k (relative i u) - remainder a W x k (relative i u) := by
  let V := offsets (listRadius a*2^k)
  let z := fun t : ℝ => triPoint x+t • relative i u
  have diff {L : ℝ} {T : Correction} (reg : Regular a.η L T) :
      DifferentiableAt ℝ (fun t => phi T V k (z t)) 0 := by
    have zero (t) : z t 0 = 0 := by
      have j : triPoint x 0 = 0 := by ext j; fin_cases j <;> simp [triPoint]
      simp [z,relative,at_zero,j]
    have d := phi_smooth (x := (0:ℝ)) (V := V) reg m.eta.le zero
      (by simp [V,offsets_iff]) (by simpa only [z,zero_smul,add_zero] using m.apart (insert 0 V))
      (fun j => by simp only [z,Pi.add_apply,Pi.smul_apply]; fun_prop) k
    exact d.differentiableAt (by norm_num)
  simp only [remainder,phi_sub]
  rw [deriv_fun_sub (diff h) (diff g)]
  ring

end Orient.Vib.Mod

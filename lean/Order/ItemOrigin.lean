import Order.SmallLists

/-! On one list the cutoff is constant near zero displacement.
In particular the affine subtraction cancels the entire force there. -/
noncomputable section
open LJ hiding phi
open Finset Filter Topology Real
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

variable {a : Params} {x L : ℝ} {U : Correction} {M : ℕ}

lemma shield_one_near (m : Margin a x) (V : Finset Lattice) (q : Patch) :
    ∀ᶠ t : ℝ in 𝓝 0, shield a V (triPoint x) (t • q) = 1 := by
  obtain ⟨S,_,hs,e⟩ := shield_factors V
  simp only [e]
  have one (i) (hi : i ∈ S) : ∀ᶠ t : ℝ in 𝓝 0,
      cap (a.pairTol*√a.β*‖triPoint x i.1-triPoint x i.2‖)
        ‖(t • q) i.1-(t • q) i.2‖ = 1 := by
    obtain ⟨b,c,d⟩ := hs i hi
    have p := mul_pos (mul_pos m.tol (sqrt_pos.mpr m.beta))
      (m.eta.trans (m.apart _ _ b _ c d))
    have near : ∀ᶠ t : ℝ in 𝓝 0, ‖t • (q i.1-q i.2)‖ <
        a.pairTol*√a.β*‖triPoint x i.1-triPoint x i.2‖ :=
      (show ContinuousAt (fun t : ℝ => ‖t • (q i.1-q i.2)‖) 0 by fun_prop).eventually
        (gt_mem_nhds (by simpa))
    filter_upwards [near] with t ht
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub]
    exact fall_one (by linarith) ht.le
  exact ((eventually_all_finset S).mpr one).mono fun _ h => prod_eq_one h

lemma item_origin (m : Margin a x) (reg : Regular a.η L U) (k : ℕ) (i : Sites M) :
    fderiv ℝ (item a U x k i) 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  let q := relative i v
  let V := offsets (listRadius a*2^k)
  let F := fun t : ℝ => phi U V k (triPoint x + t • q)
  let s := (√a.β)⁻¹
  have hz : q 0 = 0 := by simp [q,relative,at_zero]
  have diff : DifferentiableAt ℝ F 0 := by
    refine (phi_smooth (x := (0:ℝ)) (V := V) (z := fun t : ℝ => triPoint x+t • q)
      reg m.eta.le (fun _ => by simp [hz,triPoint_zero]) (by simp [V,offsets_iff])
      (by simp only [zero_smul,add_zero]; exact m.apart _)
      (fun j => by simp only [Pi.add_apply,Pi.smul_apply]; fun_prop) k).differentiableAt (by norm_num)
  have lin : ∀ t : ℝ,
      deriv (fun r : ℝ => phi U V k (triPoint x + r • (t • q))) 0 = deriv F 0*t := by
    intro t
    have d := diff.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).mul_const t) (by simp)
    simpa only [one_mul,Function.comp_def,F,smul_smul] using d.deriv
  have equiv : (fun t : ℝ => item a U x k i (t • v)) =ᶠ[𝓝 0]
      (fun t : ℝ => F 0 + s*(deriv F 0*t) - F (t*s)) := by
    filter_upwards [shield_one_near m V q] with t h
    rw [item,relative_smul]
    change remainder a U x k (t • q) = _
    unfold remainder
    dsimp only
    rw [lin t,h,one_mul,smul_comm (√a.β)⁻¹ t,smul_smul t]
    simp only [F,V,s,zero_smul]
  have line := Line.along ((correction_smooth m reg k i).of_le
    (m := 2) (by norm_num)).contDiffAt (x := 0) v
  simp only [zero_add] at line
  have p := (hasDerivAt_id' (0:ℝ)).const_mul (deriv F 0)
  have r := diff.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).mul_const s) (by simp)
  have d := ((hasDerivAt_const (0:ℝ) (F 0)).add (p.const_mul s)).sub r
  change fderiv ℝ (fun u => remainder a U x k (relative i u)) 0 v = 0
  exact (line.first.unique (d.congr_of_eventuallyEq equiv)).trans (by ring)

end Orient.Vib.Mod

import Order.ExitJetsDefs

/-! Uniform bounds for the exit intensity. The neighbourhood for rebasing
depends on the moving and fixed clouds but not on the integration centre. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet.Exit
open Concrete

variable {a : Params} {U : Correction} {i j d : ℕ} {p : Period}
  {C A X : Cloud} {η K : ℝ} {k : ℕ} {F : Plane → Cloud → ℝ}

lemma moved_domain (p : Period) (C : Cloud) (u : Map) :
    ∀ x ∈ Run.move p u C, x.1 ∈ p.domain := by
  intro x hx
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
  exact wrap_mem ..

private lemma whole_here (pos : 0 < η) (sep : separated p η C)
    (jets : ∀ w Y, separated p η Y → (∀ x ∈ Y, x.1 ∈ p.domain) →
      Here Y id k (fun v => F w (Run.move p v Y)) K) :
    ∀ᶠ u in 𝓝 (id : Map), ∀ w, Here X u k (fun v => F w (Run.move p v C)) K := by
  filter_upwards [separation_near pos sep] with u h
  intro w
  have eq : (fun v => F w (Run.move p v C)) =
      (fun v => F w (Run.move p v (Run.move p u C))) ∘ rebase p C u := by
    funext v
    rw [Function.comp_apply, move_rebase h.1 (Finset.Subset.refl C)]
  rw [eq]
  exact Here.pull h.1 (jets w _ h.2 (moved_domain p C u))

lemma uniform_here (pos : 0 < η) (sep : separated p η (C ∪ A)) (dis : Disjoint C A)
    (dom : ∀ x ∈ A, x.1 ∈ p.domain)
    (jets : ∀ w Y, separated p η Y → (∀ x ∈ Y, x.1 ∈ p.domain) →
      Here Y id k (fun v => F w (Run.move p v Y)) K) (moving : Bool) :
    ∀ᶠ u in 𝓝 (id : Map), ∀ w,
      Here X u k (fun v => F w (Run.move p v C ∪ localMove p v moving A)) K := by
  cases moving with
  | true =>
    simpa only [localMove, ↓reduceIte, Run.move, Finset.image_union] using
      whole_here (X := X) pos sep jets
  | false =>
    change ∀ᶠ u in 𝓝 (id : Map), ∀ w, Here X u k (fun v => F w (Run.move p v C ∪ A)) K
    filter_upwards [mixed_near pos sep dis dom] with u h
    let Y := Run.move p u C ∪ A
    have dy : ∀ x ∈ Y, x.1 ∈ p.domain := by
      intro x hx
      exact (Finset.mem_union.mp hx).elim (moved_domain p C u x) (dom x)
    intro w
    have eq : (fun v => F w (Run.move p v C ∪ A)) =
        (fun v => F w (Run.move p v Y)) ∘ rebase p C u := by
      funext v
      rw [Function.comp_apply, show Run.move p (rebase p C u v) Y =
        Run.move p (rebase p C u v) (Run.move p u C) ∪ Run.move p (rebase p C u v) A
        from Finset.image_union .., move_rebase h.1 (Finset.Subset.refl C),
        rebase_fixed pos h.2.1 h.2.2 dom]
    rw [eq]
    exact Here.pull h.1 ((jets w Y h.2.1 dy).subset Finset.subset_union_left)

lemma add_power {R : ℝ} (hr : 2 ≤ R) (m : ℕ) : R^m + R^m ≤ R^(m+1) := by
  rw [← two_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right hr (pow_nonneg (by linarith) _)

lemma product_power {R : ℝ} {m n : ℕ} {f g : Fun} (hr : 2 ≤ R)
    (h : Bound X 8 f (R^m)) (b : Bound X 8 g (R^n)) :
    Bound X 8 (fun u => f u*g u) (R^(8+(m+n))) := by
  refine (h.mul b).weaken ?_
  rw [pow_add R 8, pow_add R m]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hr _)
    (mul_nonneg h.nonneg b.nonneg)

lemma sub_power {R : ℝ} {m : ℕ} {f g : Fun} (hr : 2 ≤ R)
    (h : Bound X 8 f (R^m)) (b : Bound X 8 g (R^m)) :
    Bound X 8 (fun u => f u-g u) (R^(m+1)) := by
  simp only [sub_eq_add_neg]
  exact (h.add b.neg).weaken (add_power hr m)

def intensityDegree (d : ℕ) := 8+((8+(1+d))+invDegree (d+1) 8)

private lemma rational_bound {R c : ℝ} {g : Fun} (hr : 2 ≤ R) (hc : |c| ≤ R)
    (nn : ∀ u, 0 ≤ g u) (b : Bound X 8 g (R^d)) :
    Bound X 8 (fun u => c*g u/(1+g u)) (R^(intensityDegree d)) := by
  let D : Fun := fun u => 1+g u
  have r : 1 ≤ R := by linarith
  have lower (u) : 1 ≤ D u := le_add_of_nonneg_right (nn u)
  have pos (u) := zero_lt_one.trans_le (lower u)
  have one : Bound X 8 (fun _ => 1) (R^d) :=
    (fixed_bound X 1 8).weaken (by rw [abs_one]; exact one_le_pow₀ r)
  have den : Bound X 8 D (R^(d+1)*D id) :=
    (one.add b).weaken ((add_power hr d).trans
      (le_mul_of_one_le_right (by positivity) (lower id)))
  have inv : Bound X 8 (fun u => (D u)⁻¹) (R^(invDegree (d+1) 8)) :=
    (inverse hr (pos id) (.of_forall fun u => (pos u).ne') den).weaken
      (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (lower id)))
  have coef : Bound X 8 (fun _ => c) (R^1) :=
    (fixed_bound X c 8).weaken (by rwa [pow_one])
  simp only [div_eq_mul_inv]
  exact product_power hr (product_power hr coef b) inv

-- First recover the derivative rules near id for a single cloud, so the
-- reciprocal rule applies. Then transport the resulting intensity jets
-- together for all centres, including when only C moves.
lemma intensity_here (n : Numeric a) (v : a.Valid) (c : a.Cold) (rate : RateScale a)
    (jets : preliminaryJets a U j d p) (ij : i ≤ j) (w : Plane) (Y : Cloud)
    (sep : separated p a.η Y) (dom : ∀ x ∈ Y, x.1 ∈ p.domain) :
    Here Y id 8 (fun u => intensity a U i p (Run.move p u Y) w)
      ((a.R j:ℝ)^(intensityDegree d)) := by
  let r := run a U
  let g : Fun := fun u => r.prelim i p w (Run.move p u Y)
  have h := whole_here (X := Y) (F := r.prelim i p) v.2.2.1 sep (jets i ij)
  have b : Bound Y 8 g ((a.R j:ℝ)^d) :=
    bound_of_here (h.mono fun _ m => ⟨_, m w⟩) (jets i ij w Y sep dom)
  have nn (u) : 0 ≤ g u := prelim_nonneg a r.spacing i p w _
  have hr : 2 ≤ (a.R j:ℝ) := (show 2 ≤ a.β by linarith [n.big,n.cold]).trans (radius_ge n j)
  have kp : 0 < a.κ := v.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have coeff : |a.κ*a.β| ≤ (a.R j:ℝ) := by
    rw [abs_of_pos (mul_pos kp c.1)]
    exact (mul_le_of_le_one_left c.1.le rate.2.2).trans (radius_ge n j)
  exact (rational_bound hr coeff nn b).here

end Orient.Swap.Jet.Exit

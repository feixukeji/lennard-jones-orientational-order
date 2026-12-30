import Order.SmallLists

/-! Scaling spacing and displacement together leaves the cutoff fixed.
Along such a ray the energy is a linear combination of two inverse powers. -/
noncomputable section
open LJ Real Finset
namespace Orient.Vib.Mod
open Concrete FinVol

def Powers (w : Window) (f : ℝ → ℝ) :=
  ∃ A B : ℝ, ∀ x : ℝ, 0 < x → f x = x^(-w.m)*A + x^(-w.n)*B

lemma Powers.sum {ι : Type} {w : Window} (S : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ S, Powers w (f i)) :
    Powers w (fun x => ∑ i ∈ S, f i x) := by
  classical
  choose! A B e using h
  refine ⟨∑ i ∈ S, A i,∑ i ∈ S, B i,?_⟩
  intro x hx
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i hi => e _ hi _ hx

def ray (a : Params) (z q : Plane) (f : ℝ → ℝ) :=
  let h := (√a.β)⁻¹
  let B := deriv (deriv f) 0/2
  B + cap (a.pairTol*√a.β*‖z‖) ‖q‖ * (a.β*(f h - f 0 - h*deriv f 0) - B)

lemma ray_add (a : Params) (z q : Plane) {f g : ℝ → ℝ} (p : ContDiffAt ℝ 2 f 0)
    (u : ContDiffAt ℝ 2 g 0) (s t : ℝ) :
    ray a z q (fun r => s*f r+t*g r) = s*ray a z q f+t*ray a z q g := by
  have along {F : ℝ → ℝ} (h : ContDiffAt ℝ 2 F 0) :
      Line F (deriv F 0) (deriv (deriv F) 0) := by
    have l := Line.along h (1:ℝ)
    simp only [smul_eq_mul,mul_one,zero_add] at l
    exact ⟨l.near,l.first.differentiableAt.hasDerivAt,l.second.differentiableAt.hasDerivAt⟩
  have d := ((along p).scale s).add ((along u).scale t)
  unfold ray
  rw [d.first.deriv,d.second.deriv]
  ring

lemma pair_powers (a : Params) {z : Plane} (hz : z ≠ 0) (q : Plane) :
    Powers a.w (fun x => pair a (x • z) (x • q)) := by
  let f := fun t : ℝ => a.w.n*‖z+t • q‖^(-a.w.m)/(a.w.m-a.w.n)
  let g := fun t : ℝ => -a.w.m*‖z+t • q‖^(-a.w.n)/(a.w.m-a.w.n)
  have p : ContDiffAt ℝ 2 (fun t : ℝ => ‖z+t • q‖) 0 :=
    (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)).norm ℝ (by simpa)
  have ne : ‖z+(0:ℝ) • q‖ ≠ 0 := by simpa
  have pf : ContDiffAt ℝ 2 f 0 :=
    (contDiffAt_const.mul (p.rpow_const_of_ne ne)).div_const _
  have pg : ContDiffAt ℝ 2 g 0 :=
    (contDiffAt_const.mul (p.rpow_const_of_ne ne)).div_const _
  refine ⟨ray a z q f,ray a z q g,?_⟩
  intro x hx
  have split : (fun t : ℝ => Gen.V a.w.m a.w.n ‖x • z+t • x • q‖) =
      fun t : ℝ => x^(-a.w.m)*f t + x^(-a.w.n)*g t := by
    funext t
    rw [smul_comm t x,← smul_add,norm_smul,Real.norm_of_nonneg hx.le,Gen.V,
      Real.mul_rpow hx.le (norm_nonneg _),Real.mul_rpow hx.le (norm_nonneg _)]
    unfold f g
    ring
  have cut : cap (a.pairTol * √a.β * ‖x • z‖) ‖x • q‖ =
      cap (a.pairTol * √a.β * ‖z‖) ‖q‖ := by
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hx.le]
    unfold cap fall
    congr 1
    rw [show a.pairTol*√a.β*(x*‖z‖) = x*(a.pairTol*√a.β*‖z‖) by ring,
      mul_left_comm 2 x,← mul_sub,← mul_sub,mul_div_mul_left _ _ hx.ne']
  rw [← ray_add a z q pf pg,← split]
  simp only [pair,ray,cut]

theorem pairs_powers {M : ℕ} (a : Params) (s : ℝ) (u : Field M) :
    Powers a.w (fun x => pairs a x s (x • u)) := by
  have t (i : Sites M) : Powers a.w (fun x => ∑ v ∈ offsets s,
      pair a (triPoint x v) (relative i (x • u) v)) := by
    apply Powers.sum (offsets s) (fun v x => pair a (triPoint x v) (relative i (x • u) v))
    intro v hv
    have e (x : ℝ) : triPoint x v = x • triPoint 1 v := Local.triPoint_smul _ _
    simp only [relative_smul,Pi.smul_apply]
    conv => arg 2; ext x; rw [e x]
    exact pair_powers a (norm_pos_iff.mp
      (zero_lt_one.trans_le (tri_le ((offsets_iff _ _).mp hv).1 _))) _
  obtain ⟨A,B,h⟩ := Powers.sum univ (fun i x => ∑ v ∈ offsets s,
    pair a (triPoint x v) (relative i (x • u) v)) (fun i _ => t i)
  refine ⟨A/2,B/2,fun x hx => ?_⟩
  dsimp only at h
  dsimp only [pairs]
  rw [← sum_div,h _ hx]
  ring

end Orient.Vib.Mod

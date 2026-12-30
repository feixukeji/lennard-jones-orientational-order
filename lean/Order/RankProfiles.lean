import Order.AverageCoeffs
import Order.RetentionLine

noncomputable section
open LJ Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

def cutoffAt (k : ℕ) (bottom : Bool) (z : Patch) (i : Lattice) :=
  let r := (2:ℝ)^k
  if bottom then (if k = 0 then 0 else fall (r/2/2) (r/2) ‖z i‖)
  else fall (r/2) r ‖z i‖

def outsideCore (k : ℕ) (z : Patch) (i : Lattice) := (2:ℝ)^k ≤ 4*(1+‖z i‖)

theorem profile_pair :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (k : ℕ) (V : Finset Lattice) (z v : Patch) (D : ℝ),
      0 ≤ D → (∀ i ∈ V, ‖v i‖ ≤ D) →
      ∃ d e : Bool → Lattice → ℝ,
        (∀ b i, Line (fun t : ℝ => cutoffAt k b (z+t • v) i) (d b i) (e b i)) ∧
        (∀ b, ∀ p ∈ Set.Icc (0:ℝ) 1, Supported V (outsideCore k z) (K*D)
          (fun i => p*cutoffAt k b z i) (fun i => p*d b i) (fun i => p*e b i)) ∧
        (∀ i ∈ V, ¬ outsideCore k z i → cutoffAt k false z i = cutoffAt k true z i) := by
  obtain ⟨K,hK,capLine⟩ := retention_line
  refine ⟨K,hK,?_⟩
  intro k V z v D _ bound
  have kp := zero_lt_one.trans_le hK
  have single (b : Bool) (i : Lattice) : ∃ d e,
      Line (fun t : ℝ => cutoffAt k b (z+t • v) i) d e ∧
      cutoffAt k b z i ∈ Set.Icc (0:ℝ) 1 ∧ |d| ≤ K*‖v i‖ ∧ |e| ≤ (K*‖v i‖)^2 ∧
      (¬ outsideCore k z i → cutoffAt k b z i = 1 ∧ d = 0 ∧ e = 0) := by
    by_cases bottom : b = true ∧ k = 0
    · obtain ⟨rfl,rfl⟩ := bottom
      have out : outsideCore 0 z i := by
        rw [outsideCore,pow_zero]
        linarith [norm_nonneg (z i)]
      refine ⟨0,0,?_,?_,?_,?_,fun h => (h out).elim⟩
      · simpa only [cutoffAt,↓reduceIte] using Line.const 0
      · simp [cutoffAt]
      · rw [abs_zero]; positivity
      · rw [abs_zero]; positivity
    let r := if b then (2:ℝ)^k/2/2 else (2:ℝ)^k/2
    have one : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    have low : (2:ℝ)^k/2/2 ≤ r := by unfold r; split <;> linarith
    have hr : 1/4 ≤ r := by linarith
    have eq (w : Patch) : cutoffAt k b w i = cap r ‖w i‖ := by
      have dbl (a : ℝ) : 2*(a/2) = a := by ring
      cases b
      · simp [cutoffAt,r,cap,dbl]
      · have nz : k ≠ 0 := fun h => bottom ⟨rfl,h⟩
        simp [cutoffAt,r,cap,nz,dbl]
    obtain ⟨d,e,line,hd,he,flat⟩ := capLine r hr (z i) (v i)
    refine ⟨d,e,?_,?_,hd,he,?_⟩
    · simpa only [eq,Pi.add_apply,Pi.smul_apply] using line
    · rw [eq]; exact step_unit _
    intro core
    have inside : ‖z i‖ < r := by unfold outsideCore at core; linarith
    rw [eq]
    exact ⟨fall_one (by linarith : r < 2*r) inside.le,flat inside⟩
  choose d e line val first second core using single
  refine ⟨d,e,line,?_,fun i _ h => (core false i h).1.trans (core true i h).1.symm⟩
  intro b p hp i hi
  have scale := mul_le_mul_of_nonneg_left (bound i hi) kp.le
  have shrink (t : ℝ) : |p*t| ≤ |t| := by
    rw [abs_mul,abs_of_nonneg hp.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hp.2
  have range := val b i
  refine ⟨⟨mul_nonneg hp.1 range.1,(mul_le_of_le_one_right hp.1 range.2).trans hp.2⟩,
    (shrink _).trans ((first b i).trans scale),
    (shrink _).trans ((second b i).trans (pow_le_pow_left₀ (by positivity) scale 2)),?_⟩
  intro h
  simp [(core b i h).2.1,(core b i h).2.2]

end Orient.Vib.Mod

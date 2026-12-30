import Order.DriftLinear

noncomputable section
open LJ Real Filter Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

def guardShift (a : Params) (U : Correction) (l : ℝ) (k : ℕ) (h q : Patch) :=
  Mod.listDrift a U (offsets (listRadius a*2^k)) k (triPoint l) q h 0

theorem guard_pricing (w : Window) :
    ∀ᶠ a in table w, ∀ {l L : ℝ} {U : Correction}, Margin a (l/2) →
    Regular a.η L U → PlaneNorm a.η U a.normBudget → ∀ k : ℕ,
    let d := listWidth (listRadius a*2^k)
    let W := (4/63:ℝ)^k
    ∀ h : Patch, h 0 = 0 → ∀ D ≥ (0:ℝ), (∀ v, hex v ≤ d → ‖h v‖ ≤ D) →
    ∀ q : Patch, q 0 = 0 →
    |guardShift a U l k h q| ≤ W*D*1 ∧
    ∀ q' : Patch, q' 0 = 0 → ∀ g ≥ (0:ℝ), (∀ v, hex v ≤ d → ‖q v-q' v‖^2 ≤ g) →
      |guardShift a U l k h q - guardShift a U l k h q'| ≤ W*(D^2*(1+1)+g) := by
  have direct : ∀ᶠ a in table w, ∀ {l L : ℝ} {U : Correction}, Margin a (l/2) →
      Regular a.η L U → PlaneNorm a.η U a.normBudget → ∀ (k : ℕ) (h q : Patch) (D : ℝ),
      h 0 = 0 → q 0 = 0 → 0 ≤ D → (∀ i ∈ insert 0 (offsets (listRadius a*2^k)), ‖h i‖ ≤ D) →
      |guardShift a U l k h q| ≤ (4/63:ℝ)^k*D := by
    apply Mod.norm_after_tolerance
    intro η τ he ht
    obtain ⟨A,ha,line⟩ := Mod.difference_line he ht (Mod.radius_pos w).le
    refine ⟨A,ha,?_⟩
    intro a eta tol rad hβ nn price l L U mar reg norm k h q D hh hq hd dh
    rw [← rad] at line
    have low : l/2 < l := by linarith only [mar.eta,mar.gap]
    obtain ⟨_,_,_,est,_⟩ := line mar eta tol hβ reg norm nn k (triPoint l) q h 0 D
      (triPoint_zero _) hq hh rfl (tri_apart low _) hd dh
      (fun i _ => by rwa [Pi.zero_apply,norm_zero])
    exact est.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) price) hd)
  filter_upwards [direct,Mod.guard_table w] with a bound guard
  intro l L U mar reg norm k d W h hh D hd size q hq
  let V := offsets (listRadius a*2^k)
  have dh (i) (hi : i ∈ insert 0 V) : ‖h i‖ ≤ D := size i (list_distance hi)
  constructor
  · rw [mul_one]
    exact bound mar reg norm k h q D hh hq hd dh
  intro q' hq' g hg gap
  have sep : Apart (l/2) (triPoint l + (0 : Patch)) (insert 0 V) := by
    rw [add_zero]
    exact tri_apart (by linarith only [mar.eta,mar.gap]) _
  have zero {R : ℝ} (hr : 0 ≤ R) : ∀ i ∈ insert 0 V, ‖(0 : Patch) i‖ ≤ R := by
    intro i _
    rwa [Pi.zero_apply,norm_zero]
  have diff (i) (hi : i ∈ insert 0 V) : ‖(q-q') i‖ ≤ √g := by
    rw [Pi.sub_apply]
    exact le_sqrt_of_sq_le (gap i (list_distance hi))
  have est := (guard mar reg norm k q' 0 (q-q') (√g) hq' rfl (by simp [hq,hq'])
    sep (sqrt_nonneg _) (zero (sqrt_nonneg _)) diff).2.2 h 0 D hh rfl hd dh (zero hd)
  rw [add_zero,add_sub_cancel] at est
  refine est.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [sq_nonneg (√g-D),sq_sqrt hg,sq_nonneg D,hg]

end Orient.Vib.Pinned.Net

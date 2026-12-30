import Order.OffsetMoment
import Order.MaxMoment
import Order.ForceData

noncomputable section
open LJ Real Finset MeasureTheory
namespace Orient.Vib.Mod
open Concrete Cpl

theorem offset_max {B c : ℝ} (hb : 1 ≤ B) (hc : 0 < c) :
    ∃ K > 0, ∀ {M k : ℕ} {a : Params} {U : Correction} {x C t : ℝ},
      Valid a U x c C M → 8*B*2^k ≤ M → 0 < t →
      ∀ (n top : ℕ) (i : Sites M),
      ∃ g, Budget (measure (FinVol.regularBase a U top x n) t)
        g (K*((k:ℝ)+1)^2*(9/8:ℝ)^k) ∧ ∀ z, 0 < g z ∧
          ∀ v ∈ listSites B k, ‖relative i ((pack M).symm z) v‖^2 ≤ g z := by
  obtain ⟨K, hK, moment⟩ := offset_moment hb hc
  have hi := incidence_pos B
  refine ⟨1 + 2 * (1 + incidenceCost B * K), by positivity, ?_⟩
  intro M k a U x C t p hm ht n top i
  let P := measure (FinVol.regularBase a U top x n (M := M)) t
  have : IsProbabilityMeasure P := Mod.probability (p.homogeneous top n).toWeight ht
  have component (j : Fin 2) := max_moment (P := P) (listSites B k)
    (fun v z => relative i ((pack M).symm z) v j) hi.le hK.le
    (by positivity : 0 < (k : ℝ) + 1) k (list_count (zero_le_one.trans hb) k)
    (fun v hv => moment p hm ht n top i v hv j)
  obtain ⟨g₀, b₀, h₀⟩ := component 0
  obtain ⟨g₁, b₁, h₁⟩ := component 1
  have base : Budget P (fun _ => 1) 1 := ⟨integrable_const _, by simp⟩
  refine ⟨_, (base.add (b₀.add b₁)).mono ?_, ?_⟩
  · have scale : 1 ≤ ((k : ℝ) + 1)^2 * (9/8 : ℝ)^k :=
      one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))) (one_le_pow₀ (by norm_num))
    linarith only [scale]
  intro z
  refine ⟨add_pos_of_pos_of_nonneg zero_lt_one (add_nonneg (h₀ z).1 (h₁ z).1), ?_⟩
  intro v hv
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
  exact (add_le_add ((h₀ z).2 v hv) ((h₁ z).2 v hv)).trans (le_add_of_nonneg_left zero_le_one)

end Orient.Vib.Mod

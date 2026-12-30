import Orient.Records
import Orient.PerLim.Energy

open LJ LJ.Local
open scoped Classical
noncomputable section
namespace Orient

private def baseArea (ℓ q : ℝ) (S : Set Plane) (x : Plane) : ℝ :=
  (∑' y : S, ∑' z : S, if Good ℓ q S x ∧ Good ℓ q S y ∧ Good ℓ q S z ∧
    near ℓ x y ∧ near ℓ x z ∧ near ℓ y z then
    |Local.cross (y.val-x) (z.val-x)|/2 else 0) / (6*(Real.sqrt 3/2)*ℓ^2)

private lemma baseArea_mem {ℓ : ℝ} (hl : 0 < ℓ) (q : ℝ) (S : Set Plane) (x : Plane) :
    baseArea ℓ q S x ∈ Set.Icc 0 10 := by
  unfold baseArea
  refine ⟨div_nonneg (tsum_nonneg fun y => tsum_nonneg fun z => ?_) (by positivity), ?_⟩
  · split <;> positivity
  by_cases hx : Good ℓ q S x
  case neg => simp [hx]
  obtain ⟨_, v, hv, hm, hex, _⟩ := hx
  let e : Fin 6 ↪ S := ⟨fun i => ⟨v i, (hm i).1⟩, fun _ _ h => hv (congrArg Subtype.val h)⟩
  let s := Finset.univ.map e
  -- Both ordered vertices range over the same six neighbours of the base.
  have bound (f : S → ℝ) (B : ℝ) (supp : ∀ y : S, ¬ near ℓ x y → f y = 0)
      (ub : ∀ y, f y ≤ B) : (∑' y, f y) ≤ 6 * B := by
    rw [tsum_eq_sum (s := s) (by
      intro y hy
      apply supp y
      intro hn
      obtain ⟨i, hi⟩ := hex y y.property hn
      exact hy (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, Subtype.ext hi⟩))]
    simpa [s, nsmul_eq_mul] using Finset.sum_le_card_nsmul s f B (fun y _ => ub y)
  apply (div_le_iff₀ (by positivity)).mpr
  refine le_trans (bound _ (6 * ((13/10 * ℓ)^2/2)) ?_ ?_) ?_
  · intro y hy
    simp [hy]
  · intro y
    refine bound _ _ (fun z hz => by simp [hz]) (fun z => ?_)
    split
    · next h =>
        obtain ⟨_, _, _, hy, hz, _⟩ := h
        rw [pow_two]
        exact div_le_div_of_nonneg_right ((cross_abs_le _ _).trans
          (mul_le_mul hy.2 hz.2 (norm_nonneg _) (by positivity))) (by norm_num)
    · positivity
  · have hs : 3/2 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg ℓ), sq_nonneg ℓ]

theorem skip_area {ℓ q η : ℝ} {p : Period} {Y : Cloud}
    (hl : 0 < ℓ) (hη : 0 < η) (sep : separated p η Y) (K : Finset Plane) :
    covered p ℓ q Y ∅ - covered p ℓ q Y K ∈ Set.Icc 0 (10 * (K.card : ℝ)) := by
  let S := (p.lift (points Y)).val
  let A := Y.filter fun x => x.1 ∈ K
  have loss : covered p ℓ q Y ∅ - covered p ℓ q Y K = ∑ x ∈ A, baseArea ℓ q S x.1 := by
    dsimp only [covered, A]
    rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.1 ∈ K <;> simp [hx, baseArea, S]
  have hA : A.card ≤ K.card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun _ hx => (Finset.mem_filter.mp hx).2) ?_
    intro a ha b hb he
    by_contra hne
    have hpos := hη.trans (sep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne)
    have hu : sepDist p a.1 b.1 ≤ ‖a.1 - b.1 + p.shift 0‖ :=
      ciInf_le (f := fun v => ‖a.1 - b.1 + p.shift v‖)
        ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ 0
    exact hpos.not_ge (by simpa [he] using hu)
  rw [loss]
  refine ⟨Finset.sum_nonneg fun x _ => (baseArea_mem hl q S x.1).1, ?_⟩
  calc
    _ ≤ ∑ _ ∈ A, (10 : ℝ) := Finset.sum_le_sum fun x _ => (baseArea_mem hl q S x.1).2
    _ = 10 * (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by gcongr

end Orient

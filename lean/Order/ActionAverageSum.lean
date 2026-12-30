import Order.ActionAverageMotion
import Orient.Evo.Dyn.Patches

/-! Uniform counting and summation of the labelled integrals. All
constants in the estimate precede the choice of the kernel and its bound. -/
noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Action.Average
open Swap.Jet Concrete

variable {X : Cloud} {k : ℕ} {K : ℝ} {g : Fun}

private lemma regular_zero (X : Cloud) (k : ℕ) : RegularAt X k (fun _ => 0) 0 := by
  refine ⟨zero_bound X k, ?_⟩
  have eq (l : Swap.Word) : Run.partials l (fun _ => 0) = fun _ => 0 := by
    induction l with
    | nil => rfl
    | cons o l ih => simp [Run.partials, ih]
  intro l _ _
  rw [eq]
  exact continuousAt_const

private lemma regular_sum {ι : Type} (s : Finset ι) (f : ι → Fun)
    (h : ∀ i ∈ s, RegularAt X k (f i) K) :
    RegularAt X k (fun u => ∑ i ∈ s, f i u) (s.card * K) := by
  induction s using Finset.induction_on with
  | empty => simpa using regular_zero X k
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    rw [add_comm ((s.card:ℝ)*K)]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

private lemma regular_tsum {ι : Type} [Finite ι] (f : ι → Fun)
    (h : ∀ i, RegularAt X k (f i) K) :
    RegularAt X k (fun u => ∑' i, f i u) (Nat.card ι * K) := by
  let _ := Fintype.ofFinite ι
  simp only [tsum_fintype, Nat.card_eq_fintype_card]
  simpa only [Finset.card_univ] using regular_sum Finset.univ f (fun i _ => h i)

-- Division by a fixed scalar also covers a vanishing radius.
private lemma regular_div (h : RegularAt X k g K) (c : ℝ) :
    RegularAt X k (fun u => g u / c) (K / |c|) := by
  have val : |g id / c| ≤ K / |c| :=
    (abs_div _ _).trans_le (div_le_div_of_nonneg_right h.1.value (abs_nonneg _))
  have cont : ContinuousAt (fun u => g u / c) id :=
    (show ContinuousAt g id from h.2 [] (by simp) (by simp)).div_const c
  induction k generalizing g with
  | zero =>
    refine ⟨val, fun l len _ => ?_⟩
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)]
    exact cont
  | succ k ih =>
    have b := h.1
    rw [Bound] at b
    have step (o) (ho : Allowed X o) :
        RegularAt X k (diff o (fun u => g u / c)) (K / |c|) := by
      have d : RegularAt X k (diff o g) K := ⟨b.2.2 o ho, h.2.partial o ho⟩
      have eq : diff o (fun u => g u / c) = fun u => diff o g u / c := by
        funext u
        exact deriv_div_const c
      rw [eq]
      exact ih d ((abs_div _ _).trans_le
        (div_le_div_of_nonneg_right d.1.value (abs_nonneg _)))
        ((show ContinuousAt (diff o g) id from d.2 [] (by simp) (by simp)).div_const c)
    refine ⟨?_, continuous_succ cont fun o ho => (step o ho).2⟩
    rw [Bound]
    exact ⟨val, fun o ho => (b.2.1 o ho).mono fun _ d => d.div_const c,
      fun o ho => (step o ho).1⟩

variable {r : Run} {j : ℕ} {p : Period}

private lemma label_count (r : Run) (j : ℕ) (C : Cloud) {N : ℕ} (le : C.card ≤ N) :
    Nat.card (r.labels j C) ≤ N ^ Nat.card (r.band j) := by
  let _ := (Dyn.band_finite r j).fintype
  let index : r.labels j C → r.band j → C.image Prod.fst := fun f i =>
    ⟨f.val i, by
      obtain ⟨x, hx, e⟩ := f.property.2.1 i i.property
      exact Finset.mem_image.mpr ⟨x, hx, e.symm⟩⟩
  have inj : Function.Injective index := by
    intro f g e
    refine Subtype.ext (funext fun i => ?_)
    by_cases h : i ∈ r.band j
    · exact congrArg Subtype.val (congrFun e ⟨i,h⟩)
    exact (f.property.2.2 i h).trans (g.property.2.2 i h).symm
  refine (Nat.card_le_card_of_injective index inj).trans ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact Nat.pow_le_pow_left (Finset.card_image_le.trans le) _

variable {α : Type} [MeasurableSpace α] {F : Cloud → Cloud → Patch → α → ℝ}
  (μ : Measure α) [IsFiniteMeasure μ]

private lemma Terms.sum (h : Terms r j p F K) (hη : 0 < r.a.η) (nn : 0 ≤ K)
    (ok : r.sectorOK j p X) {N : ℕ} (le : X.card ≤ N) :
    RegularAt X 7 (fun u => ∑ D ∈ X.powerset, ∑' f : r.labels j (X \ D),
      ∫ x, motion r j p F (X \ D) D f.val x u ∂μ)
      ((2:ℝ)^N * ((N:ℝ)^Nat.card (r.band j) * (K * μ.real univ))) := by
  let G (D : Cloud) (f : r.labels j (X \ D)) : Fun :=
    fun u => ∫ x, motion r j p F (X \ D) D f.val x u ∂μ
  have pos := mul_nonneg nn (show 0 ≤ μ.real univ from measureReal_nonneg)
  have inner (D) (hd : D ∈ X.powerset) :
      RegularAt X 7 (fun u => ∑' f, G D f u) ((N:ℝ)^Nat.card (r.band j) * (K * μ.real univ)) := by
    have union := Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hd)
    have valid : r.sectorOK j p (X \ D ∪ D) := by rwa [union]
    have dis : Disjoint (X \ D) D :=
      Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 hy
    have term (f : r.labels j (X \ D)) : RegularAt X 7 (G D f) (K * μ.real univ) := by
      have v := h.integral μ hη valid dis f
      rw [union] at v
      exact v
    let _ := labels_finite r j (X \ D)
    refine (regular_tsum (G D) term).weaken (mul_le_mul_of_nonneg_right ?_ pos)
    exact_mod_cast label_count r j (X \ D) ((Finset.card_le_card Finset.sdiff_subset).trans le)
  refine (regular_sum X.powerset (fun D u => ∑' f, G D f u) inner).weaken ?_
  rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) le)
    (mul_nonneg (by positivity) pos)

theorem words (hη : 0 < r.a.η) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (F : Cloud → Cloud → Patch → α → ℝ) (K : ℝ), 0 ≤ K →
      Terms r j p F K → sectorWords r j p (summed r j p μ F) (A*K) := by
  obtain ⟨R, _, pack⟩ := card_bound p hη
  obtain ⟨N, hN⟩ := exists_nat_gt R
  let A := (2:ℝ)^N * (N:ℝ)^Nat.card (r.band j) * μ.real univ / |(r.a.R j:ℝ)^2|
  refine ⟨max 1 A, le_max_left _ _, fun F K nn h => ?_⟩
  have reg (X) (ok : r.sectorOK j p X) :
      RegularAt X 7 (fun u => summed r j p μ F (Run.move p u X)) (max 1 A*K) := by
    have le : X.card ≤ N := by
      exact_mod_cast (pack X ok.1 (fun x hx => (ok.2 x hx).1)).trans hN.le
    have b := regular_div (h.sum μ hη nn ok le) ((r.a.R j:ℝ)^2)
    refine (b.weaken (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (le_max_right 1 A) nn))).congr ?_
    · unfold A
      ring
    filter_upwards [sector_near ok hη] with u hu
    exact (summed_move μ F hu.1 hu.2).symm
  constructor
  · intro X
    by_cases ok : r.sectorOK j p X
    · have b := (reg X ok).1.value
      rw [p.move_id (fun x hx => (ok.2 x hx).1)] at b
      exact b
    rw [summed, ite_eq_right ok, abs_zero]
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) nn
  exact fun X ok => ⟨(reg X ok).1.here, (reg X ok).2⟩

end Orient.Evo.Action.Average

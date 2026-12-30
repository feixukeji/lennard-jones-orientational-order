import LJLow.CrRatioLocal
import LJLow.Frz
import LJLow.Struct

/-! # Energy of a measurable region for frozen configurations -/

open MeasureTheory Set Filter Topology
open scoped Real ContDiff FourierTransform SchwartzMap
namespace LJ.Low.Index
open LJ SPair
variable {m n ℓ : ℝ} {S : Finset Site} {ι : Type*} [Fintype ι] {x : ι → Plane}

abbrev Bonds (Y : Set Plane) := {p : Plane × Plane // p.1 ∈ Y ∧ p.2 ∈ Y ∧ p.1 ≠ p.2}

open Classical
/-- Sum of the site charges, written as a sum of directed bonds with
first endpoint in the region. -/
noncomputable def pairTerm (P : SPair m n ℓ) (Y D : Set Plane) (p : Bonds Y) : ℝ :=
  if p.val.1 ∈ D then P.w (p.val.1 - p.val.2) else 0

noncomputable def signal (G : Ker) (Y : Set Plane) (z : Plane) :=
  ∑' p : Y, G.F (z - p.val)

noncomputable def energy (P : SPair m n ℓ) (G : Ker) (Y D : Set Plane) :=
  (∑' p, pairTerm P Y D p) + ∫ z in D, signal G Y z ^ 2

lemma pair_pos (P : SPair m n ℓ) (Y D : Set Plane) (p : Bonds Y) :
    0 ≤ pairTerm P Y D p := by
  unfold pairTerm; split
  · exact P.w_nonneg (sub_ne_zero.mpr p.property.2.2)
  · exact le_rfl

lemma pair_mono (P : SPair m n ℓ) (Y : Set Plane) {D D' : Set Plane} (hd : D ⊆ D')
    (p : Bonds Y) : pairTerm P Y D p ≤ pairTerm P Y D' p := by
  by_cases h : p.val.1 ∈ D
  · simp [pairTerm,h,hd h]
  · simpa [pairTerm,h] using pair_pos P Y D' p

lemma pair_summable (P : SPair m n ℓ) (hl : 0 < ℓ)
    (hx : Function.Injective (Sum.elim x fun p : {p : Site // p ∉ S} => triPoint ℓ p.1))
    (D : Set Plane) : Summable (pairTerm P (frY ℓ S x) D) := by
  classical
  refine summable_of_sum_le (c := P.phiB S x) (pair_pos _ _ _) (fun T => ?_)
  have ht := P.pairs_le hl hx (T.image Subtype.val) (by
    intro q hq
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hq
    exact p.property)
  rw [Finset.sum_image Subtype.val_injective.injOn] at ht
  refine (Finset.sum_le_sum (fun p _ => ?_)).trans ht
  simpa [pairTerm] using pair_mono P _ (subset_univ D) p

lemma energy_total (P : SPair m n ℓ) (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (hx : Function.Injective (Sum.elim x fun p : {p : Site // p ∉ S} => triPoint ℓ p.1))
    {G : Ker} {ε : ℝ} (hG : P.K.Minorant G ε) :
    Integrable (fun z => signal G (frY ℓ S x) z ^ 2) ∧
    energy P G (frY ℓ S x) univ ≤ 2 * P.dB S x := by
  classical
  obtain ⟨Γ,_,hΓ,hΓi,h⟩ := P.k1_frozen hn hm hl hx G hG.rapid hG.le hG.zero
  have he : signal G (frY ℓ S x) = Γ := funext (fun z => (hΓ z).tsum_eq)
  unfold energy
  rw [he,setIntegral_univ]
  refine ⟨hΓi,?_⟩
  apply le_of_tendsto ((pair_summable P hl hx univ).hasSum.add_const (∫ z, Γ z ^ 2))
  refine Eventually.of_forall (fun T => ?_)
  have ht := h (T.image Subtype.val) (by
    intro q hq
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hq
    exact p.property)
  rw [Finset.sum_image Subtype.val_injective.injOn] at ht
  simpa [pairTerm] using ht

lemma signed_signal (P : SPair m n ℓ) (hl : 0 < ℓ)
    (hx : Function.Injective (Sum.elim x fun p : {p : Site // p ∉ S} => triPoint ℓ p.1))
    {G : Ker} {ε : ℝ} (hG : P.K.Minorant G ε) (z : Plane) :
    signal G (frY ℓ S x) z = ∑ k, sgn S ι k * G.F (z - spt ℓ S x k) := by
  classical
  obtain ⟨C,_,hC⟩ := hG.rapid 3
  have hp : HasSum (fun p : Site => G.F (z - triPoint ℓ p)) 0 := by
    have h := G.poisson hl (r := 3) (D := C) (by norm_num) (fun y => by
      have := (hC y).1; norm_num at this; exact this) (fun ξ hξ => ?_) z
    · rwa [hG.zero,mul_zero] at h
    · have hu := hG.le ξ
      rw [P.dual ξ hξ] at hu
      nlinarith
  have he := tsum_notMem hp.summable S
  rw [hp.tsum_eq,zero_sub] at he
  have ht : HasSum (fun p : {p : Site // p ∉ S} => G.F (z - triPoint ℓ p.1))
      (-∑ s : S, G.F (z - triPoint ℓ s.1)) := by
    rw [← he]; exact (hp.summable.subtype _).hasSum
  have hf : HasSum (fun k => G.F (z - Sum.elim x (fun p : {p : Site // p ∉ S} => triPoint ℓ p.1) k))
      (∑ i, G.F (z - x i) + -∑ s : S, G.F (z - triPoint ℓ s.1)) :=
    HasSum.sum (hasSum_fintype fun i => G.F (z - x i)) ht
  unfold signal
  apply HasSum.tsum_eq
  simp only [Fintype.sum_sum_type, sgn, spt, sites, Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul,
    Finset.sum_neg_distrib]
  refine ((Equiv.ofInjective _ hx).symm.hasSum_iff.mpr hf).congr_fun (fun p => ?_)
  simp only [Function.comp_apply, Equiv.apply_ofInjective_symm hx p]

lemma energy_mono (P : SPair m n ℓ) (hn : 2 < n) (hm : n < m) (hl : 0 < ℓ)
    (hx : Function.Injective (Sum.elim x fun p : {p : Site // p ∉ S} => triPoint ℓ p.1))
    {G : Ker} {ε : ℝ} (hG : P.K.Minorant G ε) {D D' : Set Plane} (hd : D ⊆ D') :
    energy P G (frY ℓ S x) D ≤ energy P G (frY ℓ S x) D' := by
  refine add_le_add ((pair_summable P hl hx D).tsum_le_tsum (pair_mono P _ hd) (pair_summable P hl hx D')) ?_
  exact setIntegral_mono_set (energy_total P hn hm hl hx hG).1.integrableOn
    (Eventually.of_forall fun z => sq_nonneg _) (Eventually.of_forall hd)

end LJ.Low.Index

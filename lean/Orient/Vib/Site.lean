import Orient.Vib.Lists
import Orient.Vib.Orbit

/-! The value estimate in (A.1), including the unpaired bottom scale.
Only a bound on the length of the list is needed in addition to separation. -/
noncomputable section
open LJ hiding phi box
open MeasureTheory hiding average
open Orient.Concrete Finset
namespace Orient.Vib
variable {η δ : ℝ} {U : Correction} {z : Patch} {V : Finset Lattice}

lemma avg_integral_bound {g : ℝ → ℝ} {C : ℝ} (h : ∀ t ∈ Set.Icc (0:ℝ) 1, |g t| ≤ C) :
    |∫ t in Set.Icc (0:ℝ) 1, g t| ≤ C := by
  simpa [Real.norm_eq_abs,Real.volume_real_Icc] using
    norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0:ℝ) 1)
      (f := g) (C := C) (by simp [Real.volume_Icc])
      (fun t ht => by rw [Real.norm_eq_abs]; exact h t ht)

lemma insertion_bound (h : PlaneNorm η U δ) (hz : z 0 = 0)
    (hv : 0 ∉ V) (sep : Apart η z (insert 0 V)) (t : ℝ) :
    |insertion U V t z| ≤ δ := by
  rw [insertion_eq]
  refine avg_integral_bound fun p hp => average_bound (fun i _ => retention hp _ _ _) ?_
  intro S hS
  exact root_bound h hz (notMem_mono hS hv) (fun i hi j hj =>
    sep _ (insert_subset_insert _ hS hi) _ (insert_subset_insert _ hS hj))

private lemma weight_bound {p t x : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : 0 < t)
    (hx : 0 ≤ x) (hd : 0 ≤ δ) :
    |p*fall (t/2) t x - p*fall (t/2/2) (t/2) x| * (δ*((1+x)^6)⁻¹) ≤
      δ*((t/4)^6)⁻¹ := by
  by_cases h : x ≤ t/4
  · rw [fall_one (half_lt_self ht) (by linarith : x ≤ t/2),
      fall_one (half_lt_self (half_pos ht)) (by linarith : x ≤ t/2/2),
      sub_self,abs_zero,zero_mul]
    positivity
  have a := retention hp (t/2) t x
  have b := retention hp (t/2/2) (t/2) x
  have e : |p*fall (t/2) t x - p*fall (t/2/2) (t/2) x| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2]
  refine (mul_le_of_le_one_left (by positivity) e).trans ?_
  apply mul_le_mul_of_nonneg_left _ hd
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith : t/4 ≤ 1+x) 6)

private lemma lattice_delta (f : Finset Lattice → ℝ) (i : Lattice) (S : Finset Lattice) :
    delta f i S = f (insert i S) - f S := by unfold delta; congr! 5

lemma phi_bound (h : PlaneNorm η U δ) (hd : 0 ≤ δ) (hz : z 0 = 0)
    (hv : 0 ∉ V) (sep : Apart η z (insert 0 V)) {k : ℕ} (hk : k ≠ 0) :
    |phi U V k z| ≤ V.card * (δ*(((2:ℝ)^k/4)^6)⁻¹) := by
  let t := (2:ℝ)^k
  have ht : 0 < t := by positivity
  rw [phi,ite_eq_right hk,insertion_eq,insertion_eq,
    ← integral_sub (integrable_rank U V t z) (integrable_rank U V (t/2) z)]
  apply avg_integral_bound
  intro p hp
  have d (i) (hi : i ∈ V) (S : Finset Lattice) (hs : S ⊆ V.erase i) :
      |delta (rootDiff U z) i S| ≤ δ*((1+‖z i‖)^6)⁻¹ := by
    have g := hs.trans (erase_subset _ _)
    have sub := insert_subset_insert (0:Lattice) (insert_subset hi g)
    rw [lattice_delta]
    exact root_change h hz (ne_of_mem_of_not_mem hi hv) (notMem_mono g hv)
      (notMem_mono hs (notMem_erase _ _)) (fun a ha b hb => sep _ (sub ha) _ (sub hb))
  refine (average_change (I := V) (f := rootDiff U z) (B := fun i => δ*((1+‖z i‖)^6)⁻¹)
    (fun i _ => retention hp (t/2) t ‖z i‖)
    (fun i _ => retention hp (t/2/2) (t/2) ‖z i‖) ?_).trans ?_
  · intro i hi S hs
    apply d i hi S
    convert hs using 1
    congr! 4
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := V) (fun i _ => weight_bound hp ht (norm_nonneg (z i)) hd))

lemma offsets_count {B t : ℝ} (hb : 0 ≤ B) (ht : 1 ≤ t) :
    ((offsets (B*t)).card:ℝ) ≤ (4*B+3)^2 * t^2 := by
  let N := ⌈2*(B*t)⌉₊
  have a : (offsets (B*t)).card ≤ (box N).card :=
    (card_filter_le _ _).trans card_erase_le
  have e : (box N).card = (2*N+1)^2 := by
    rw [Concrete.box,card_product,Int.card_Icc,show (↑N+1-(-(N:ℤ))).toNat = 2*N+1 by omega,pow_two]
  have ht' : 0 < t := by linarith
  have h : (N:ℝ) < 2*(B*t)+1 := Nat.ceil_lt_add_one (by positivity)
  refine le_trans (Nat.cast_le.mpr (a.trans_eq e)) ?_
  push_cast
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

def siteCost (B : ℝ) := 1+(4*B+3)^2*4^6

lemma dyadic_bound (h : PlaneNorm η U δ) (hd : 0 ≤ δ) (hz : z 0 = 0)
    {B : ℝ} (hb : 0 ≤ B) (k : ℕ) (sep : Apart η z (insert 0 (offsets (B*2^k)))) :
    ‖phi U (offsets (B*2^k)) k z‖ ≤ siteCost B*δ*(1/16:ℝ)^k := by
  have hv : 0 ∉ offsets (B*2^k) := by simp [offsets_iff]
  rw [Real.norm_eq_abs]
  by_cases hk : k = 0
  · subst k
    simp only [phi,↓reduceIte,sub_zero,pow_zero,mul_one] at *
    refine (insertion_bound h hz hv sep _).trans (le_mul_of_one_le_left hd ?_)
    unfold siteCost
    exact le_add_of_nonneg_right (by positivity)
  refine (phi_bound h hd hz hv sep hk).trans ?_
  have w := offsets_count hb (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := k))
  refine (mul_le_mul_of_nonneg_right w (by positivity)).trans ?_
  rw [show (1/16:ℝ)^k = ((2:ℝ)^k)⁻¹^4 by
    rw [inv_pow,← pow_mul,mul_comm k,pow_mul,← inv_pow]; norm_num]
  unfold siteCost
  field_simp
  nlinarith

def terms (a : Params) (U : Correction) (l : ℝ) (k : ℕ) :=
  phi U (offsets (listRadius a * 2^k)) k (triPoint l)

lemma tri_apart {l : ℝ} (he : η < l) (S : Finset Lattice) :
    Apart η (triPoint l) S := by
  intro i _ j _ hij
  rw [triPoint_sub]
  apply he.trans_le
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_triPoint_sq]
  exact le_mul_of_one_le_right (sq_nonneg l) (one_le_hexNat ⟨_,sub_ne_zero.mpr hij⟩)

lemma terms_sum {a : Params} (ha : 0 ≤ listRadius a) (h : PlaneNorm η U δ) (hd : 0 ≤ δ)
    {l : ℝ} (he : η < l) :
    Summable (terms a U l) ∧ |site a U l| ≤ siteCost (listRadius a)*δ*(16/15) := by
  have hz : triPoint l 0 = 0 := by ext i; fin_cases i <;> simp [triPoint]
  have b := fun k => dyadic_bound h hd hz ha k (tri_apart he _)
  have g := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/16)
    (by norm_num)).mul_left (siteCost (listRadius a)*δ)
  have s : Summable (terms a U l) := Summable.of_norm_bounded g b
  refine ⟨s,?_⟩
  change |∑' k, terms a U l k| ≤ _
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm s.norm).trans ((s.norm.tsum_le_tsum b g).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

lemma site_change {a : Params} (ha : 0 ≤ listRadius a) {W : Correction} {l : ℝ}
    (hu : Summable (terms a U l)) (hw : Summable (terms a W l))
    (h : PlaneNorm η (U-W) δ) (hd : 0 ≤ δ) (he : η < l) :
    |site a U l-site a W l| ≤ siteCost (listRadius a)*δ*(16/15) := by
  change |(∑' k, terms a U l k) - ∑' k, terms a W l k| ≤ _
  rw [← hu.tsum_sub hw]
  simpa only [terms,site,phi_sub] using (terms_sum ha h hd he).2

end Orient.Vib

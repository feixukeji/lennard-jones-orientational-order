import SunHu.DefZeroBits

/-! The patch count in (4.6). Contrasts can be measured by any scalar
signed projection of the matrix gradient. The comparison rotation
cancels by taking the two averages on the same chart. -/
open Finset Real
open scoped Classical
noncomputable section
namespace SunHu.Defect

variable {α ι η : Type*}

theorem incidence {A : Finset α} {S : Finset ι} {L : α → Finset ι}
    {w : ι → ℝ} (nw : ∀ i ∈ S, 0 ≤ w i) (sub : ∀ a ∈ A, L a ⊆ S)
    {D : ℝ} (overlap : ∀ i ∈ S, ((A.filter fun a => i ∈ L a).card:ℝ) ≤ D) :
    (∑ a ∈ A, ∑ i ∈ L a, w i) ≤ D*∑ i ∈ S, w i := by
  have e (a) (ha : a ∈ A) :
      (∑ i ∈ L a, w i) = ∑ i ∈ S, if i ∈ L a then w i else 0 := by
    rw [←sum_filter]
    exact sum_congr (by ext i; simp only [mem_filter]; exact
      ⟨fun t => ⟨sub a ha t,t⟩,fun t => t.2⟩) (fun _ _ => rfl)
  rw [sum_congr rfl e,sum_comm,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (overlap i hi) (nw _ hi)

def average (A : Finset ι) (f : ι → ℝ) := (∑ i ∈ A, f i)/A.card
theorem average_comp {Q : ℝ} {A : Finset ι} (a : A.Nonempty) (f : ι → ℝ) :
    average A (fun i => f i-Q) = average A f-Q := by
  have b : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr a
  rw [average,average,sum_sub_distrib,sum_const,nsmul_eq_mul]
  field_simp

theorem avg_sq {s : ℝ} {A : Finset ι} (a : A.Nonempty) (le : s^2 ≤ A.card)
    (f : ι → ℝ) : s^2 * (average A f)^2 ≤ ∑ i ∈ A, (f i)^2 := by
  have k := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) f
  have b : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr a
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at k
  apply (mul_le_mul_of_nonneg_right le (sq_nonneg _)).trans
  rw [average,div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left k b.le]

theorem contrast {s Q : ℝ} {A B T : Finset ι} (f : ι → ℝ)
    (a : A.Nonempty) (b : B.Nonempty) (sizeA : s^2 ≤ A.card) (sizeB : s^2 ≤ B.card)
    (ha : A ⊆ T) (hb : B ⊆ T) :
    s^2*(average A f-average B f)^2 ≤ 4*∑ i ∈ T, (f i - Q)^2 := by
  let z := fun i => f i-Q
  have k := (avg_sq a sizeA z).trans (sum_le_sum_of_subset_of_nonneg ha
    (fun _ _ _ => sq_nonneg _))
  have t := (avg_sq b sizeB z).trans (sum_le_sum_of_subset_of_nonneg hb
    (fun _ _ _ => sq_nonneg _))
  unfold z at k t
  rw [average_comp a f] at k
  rw [average_comp b f] at t
  linarith [mul_nonneg (sq_nonneg s) (sq_nonneg (average A f + average B f - 2*Q))]


theorem selection {s Q b C E : ℝ} {A B T : Finset ι} (f : ι → ℝ)
    (pa : A.Nonempty) (pb : B.Nonempty) (sizeA : s^2 ≤ A.card) (sizeB : s^2 ≤ B.card)
    (ha : A ⊆ T) (hb : B ⊆ T)
    (sp : 0 < s) (bp : 0 < b) (big : b/√s ≤ average A f - average B f)
    (patch : (∑ i ∈ T, (f i-Q)^2) ≤ C*E) :
    s ≤ 4*C/b^2*E := by
  have k := pow_le_pow_left₀ (by positivity) big 2
  rw [div_pow,sq_sqrt sp.le] at k
  have h := mul_le_mul_of_nonneg_left k (sq_nonneg s)
  rw [show s^2*(b^2/s) = s*b^2 by field_simp] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith [contrast (Q:=Q) f pa pb sizeA sizeB ha hb,patch]

theorem sqrt_weight (e : ℕ) :
    √(Marks.side e) ≤ (3/4:ℝ)^e * Marks.side e := by
  apply (sqrt_le_iff).mpr
  refine ⟨by unfold Marks.side;positivity,?_⟩
  unfold Marks.side
  rw [←mul_pow,←pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num) _

theorem weighted_patches (m : Marks α) {S : Finset ι} {L : ℕ × α → Finset ι}
    {w : ι → ℝ} (nw : ∀ i ∈ S, 0 ≤ w i) (sub : ∀ a ∈ m.selected, L a ⊆ S)
    {C D : ℝ} (cp : 0 ≤ C) (dp : 0 ≤ D)
    (overlap : ∀ e, ∀ i ∈ S,
      ((m.selected.filter (fun a => a.1 = e ∧ i ∈ L a)).card:ℝ) ≤ D)
    (payment : ∀ a ∈ m.selected, Marks.side a.1 ≤ C*∑ i ∈ L a, w i) :
    ∑ a ∈ m.selected, √(Marks.side a.1) ≤ 4*C*D*∑ i ∈ S, w i := by
  obtain ⟨n,k⟩ := exists_nat_subset_range (m.selected.image Prod.fst)
  let A := fun e => m.selected.filter (fun a => a.1 = e)
  let Z := ∑ i ∈ S, w i
  have z : 0 ≤ Z := sum_nonneg nw
  have e (l : ℕ) (_ : l ∈ range n) :
      (∑ a ∈ A l, √(Marks.side a.1)) ≤ (3/4:ℝ)^l * C * (D*Z) := by
    have b := incidence (A:=A l) nw (fun a ha => sub _ (mem_filter.mp ha).1)
      (D:=D) (fun i hi => by simpa [A,filter_filter] using overlap l i hi)
    apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (3/4:ℝ)^l*C))
    rw [mul_sum]
    apply sum_le_sum
    intro a ha
    obtain ⟨t,h⟩ := mem_filter.mp ha
    rw [←h,mul_assoc]
    exact (sqrt_weight a.1).trans (mul_le_mul_of_nonneg_left (payment _ t) (by positivity))
  have h := sum_le_sum e
  unfold A at h
  rw [←sum_mul,←sum_mul,sum_fiberwise_of_maps_to
    (show ∀ a ∈ m.selected, Prod.fst a ∈ range n from
      fun a ha => k (mem_image_of_mem _ ha))] at h
  have t : ∑ l ∈ range n, (3/4:ℝ)^l ≤ 4 := by
    linarith [geom_sum_mul_neg (3/4:ℝ) n,show 0 ≤ (3/4:ℝ)^n by positivity]
  apply h.trans
  have v := mul_le_mul_of_nonneg_right t (show 0 ≤ C*D*Z by positivity)
  unfold Z at *
  linarith


/-- The selection witnesses are averages in tiles of the same chart.
An adjoint projection onto a signed scalar component can be used for f. -/
structure Contrast (s b C E : ℝ) where
  sites : Type
  A : Finset sites
  B : Finset sites
  T : Finset sites
  f : sites → ℝ
  Q : ℝ
  nonemptyA : A.Nonempty
  nonemptyB : B.Nonempty
  sizeA : s^2 ≤ A.card
  sizeB : s^2 ≤ B.card
  subA : A ⊆ T
  subB : B ⊆ T
  large : b/√s ≤ average A f - average B f
  rigidity : ∑ i ∈ T, (f i-Q)^2 ≤ C*E

structure PatchCost (m : Marks α) (c L : ℝ) where
  site : Type
  S : Finset site
  charge : site → ℝ
  nn : ∀ i ∈ S, 0 ≤ charge i
  sum : ∑ i ∈ S, charge i ≤ L
  loss : ℝ
  loss_nn : 0 ≤ loss
  index : α → site
  inj : Set.InjOn index m.failures
  hit : ∀ x ∈ m.failures, index x ∈ S
  persists : ∀ x ∈ m.failures, 1 ≤ loss*charge (index x)
  b : ℝ
  C : ℝ
  D : ℝ
  bp : 0 < b
  cp : 0 ≤ C
  dp : 0 ≤ D
  patch : ℕ × α → Finset site
  within : ∀ a ∈ m.selected, patch a ⊆ S
  packing : ∀ e, ∀ i ∈ S,
    ((m.selected.filter (fun a => a.1 = e ∧ i ∈ patch a)).card:ℝ) ≤ D
  contrast : ∀ a ∈ m.selected, Contrast (Marks.side a.1) b C (∑ i ∈ patch a, charge i)
  scale : c*(loss+4*(4*C/b^2)*D) ≤ 1

theorem PatchCost.bound {m : Marks α} {c L : ℝ} (p : PatchCost m c L) (h : 0 < c) :
    c*m.Wplus ≤ L := by
  have k := p.sum
  have z := p.loss_nn
  have v := p.dp
  have y := p.cp
  let C := 4*p.C/p.b^2
  have t : 0 ≤ C := by unfold C;positivity
  have u (a) (ha : a ∈ m.selected) : Marks.side a.1 ≤ C*∑ i ∈ p.patch a, p.charge i := by
    let r := p.contrast a ha
    exact selection r.f r.nonemptyA r.nonemptyB r.sizeA r.sizeB r.subA r.subB
      (zero_lt_one.trans_le (Marks.side_ge _)) p.bp r.large r.rigidity
  have q := weighted_patches m p.nn p.within t v p.packing u
  have a := sum_le_sum p.persists
  rw [sum_const,nsmul_eq_mul,mul_one,←mul_sum,←sum_image p.inj] at a
  have l : m.failures.image p.index ⊆ p.S := by
    intro x hx
    obtain ⟨y,m,rfl⟩ := mem_image.mp hx
    exact p.hit y m
  have j := sum_le_sum_of_subset_of_nonneg (f:=p.charge) l (fun i hi _ => p.nn i hi)
  have e : m.Wplus ≤ (p.loss+4*C*p.D)*∑ i ∈ p.S, p.charge i := by
    unfold Marks.Wplus
    linarith [mul_le_mul_of_nonneg_left j z]
  apply (mul_le_mul_of_nonneg_left e h.le).trans
  rw [←mul_assoc]
  exact (mul_le_of_le_one_left (sum_nonneg p.nn) p.scale).trans k

end SunHu.Defect

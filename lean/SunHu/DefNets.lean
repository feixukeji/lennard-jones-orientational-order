import SunHu.Nets

/-! Dyadic selections and the net count in §5.1. A pair in S records a
point and the exponent of its scale. The same point can be selected at
several scales, while the active sets identify all coincidences. -/
open Real Finset
open scoped Classical
noncomputable section
namespace SunHu.Defect

structure Marks (α : Type*) where
  failures : Finset α
  selected : Finset (ℕ × α)

variable {α : Type*}
namespace Marks
variable (m : Marks α)

def side (e : ℕ) := (2:ℝ)^e
def W := (m.failures.card:ℝ) + ∑ a ∈ m.selected, (1 + log (side a.1))
def Wplus := (m.failures.card:ℝ) + ∑ a ∈ m.selected, √(side a.1)

theorem side_ge (i : ℕ) : 1 ≤ side i := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

theorem W_nonneg : 0 ≤ m.W :=
  add_nonneg (by positivity)
    (sum_nonneg fun i _ => add_nonneg zero_le_one (log_nonneg (side_ge _)))

theorem W_compare : m.W ≤ 2*m.Wplus := by
  have d (i : ℕ) : 1+log (side i) ≤ 2*√(side i) := by
    have s := zero_lt_one.trans_le (side_ge i)
    have k := log_le_sub_one_of_pos (sqrt_pos_of_pos s)
    rw [log_sqrt s.le] at k
    linarith
  have a := sum_le_sum (s:=m.selected) (fun i _ => d i.1)
  rw [←mul_sum] at a
  unfold W Wplus
  linarith [Nat.cast_nonneg (α:=ℝ) m.failures.card]

theorem cardinal :
    (m.failures.card:ℝ) + m.selected.card ≤ m.W ∧
    (m.failures.card:ℝ) + m.selected.card ≤ m.Wplus := by
  constructor
  · apply add_le_add_right
    simpa using sum_le_sum (s:=m.selected) (fun i _ =>
      show (1:ℝ) ≤ 1 + log (side i.1) from le_add_of_nonneg_right (log_nonneg (side_ge _)))
  · apply add_le_add_right
    simpa using sum_le_sum (s:=m.selected) (fun i _ =>
      show (1:ℝ) ≤ √(side i.1) from one_le_sqrt.mpr (side_ge _))

/-- For a dyadic s the rounded cutoff in (2.5) tests precisely s⁴ ≤ Rᵢ³. -/
def active (β B : ℝ) (i : ℕ) :=
  m.failures ∪ ((m.selected.filter (fun a => side a.1^4 ≤ Scale.R β B i ^ 3)).image Prod.snd)

theorem in_active {β B : ℝ} {i : ℕ} {x : α} :
    x ∈ m.active β B i ↔ x ∈ m.failures ∨
      ∃ a ∈ m.selected, side a.1^4 ≤ Scale.R β B i ^ 3 ∧ a.2 = x := by
  simp [active,and_assoc]

theorem card_le (β B : ℝ) (i : ℕ) : ((m.active β B i).card:ℝ) ≤ m.W := by
  apply le_trans _ m.cardinal.1
  unfold active
  exact_mod_cast (card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans (card_filter_le _ _)) _)

variable {β B : ℝ}
theorem monotone (b : 1 ≤ B) : Monotone (m.active β B) := by
  intro i j ij x h
  rw [in_active] at h ⊢
  rcases h with t|⟨a,ha,k,v⟩
  · exact Or.inl t
  have bb := zero_le_one.trans b
  refine Or.inr ⟨a,ha,k.trans ?_,v⟩
  unfold Scale.R
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b ij) (by positivity)) _

theorem installed (b : 4 ≤ B) (t : 1 ≤ β) {e i : ℕ} (h : e ≤ i) :
    side e ^ 4 ≤ Scale.R β B i ^ 3 := by
  have u : 1 ≤ (⌈β^2⌉₊:ℝ) := (one_le_pow₀ t).trans (Nat.le_ceil _)
  have q : 1 ≤ B := by linarith
  have a : (4:ℝ)^e ≤ Scale.R β B i := by
    apply (pow_le_pow_left₀ (by norm_num) b e).trans
    apply (pow_le_pow_right₀ q h).trans
    exact le_mul_of_one_le_left (by have := zero_lt_one.trans_le q; positivity) u
  unfold side
  apply le_trans _ (pow_le_pow_left₀ (by positivity : 0 ≤ (4:ℝ)^e) a 3)
  rw [←pow_mul,←pow_mul,Nat.mul_comm e 4,Nat.mul_comm e 3,pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)^4) (by norm_num : (2:ℝ)^4 ≤ 4^3) e

def waiting (i : ℕ) := m.selected.filter (fun a => i < a.1)

theorem missing (b : 4 ≤ B) (t : 1 ≤ β) (i j : ℕ) :
    (m.active β B j \ m.active β B i).card ≤ (m.waiting i).card := by
  apply le_trans _ (card_image_le (f:=Prod.snd) (s:=m.waiting i))
  apply card_le_card
  intro x hx
  obtain ⟨a,c⟩ := mem_sdiff.mp hx
  rw [in_active] at a c
  rcases a with h|⟨y,hy,_,e⟩
  · exact (c (.inl h)).elim
  have d : i < y.1 := by
    by_contra! v
    exact c (.inr ⟨y,hy,installed b t v,e⟩)
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,d⟩,e⟩

theorem wait_total (j : ℕ) :
    ∑ i ∈ range j, ((m.waiting i).card:ℝ) ≤ 2*m.W := by
  have f (i) : ((m.waiting i).card:ℝ) =
      ∑ x ∈ m.selected, if i < x.1 then 1 else 0 := (sum_boole _ _).symm
  simp_rw [f]
  rw [sum_comm]
  have k (x : ℕ × α) (_ : x ∈ m.selected) :
      (∑ i ∈ range j, if i < x.1 then (1:ℝ) else 0) ≤ 2 * (1 + log (side x.1)) := by
    rw [sum_boole,side,log_pow]
    have p : ((range j).filter (fun i => i < x.1)).card ≤ x.1 := by
      apply le_trans _ (card_range x.1).le
      exact card_le_card (fun _ h => mem_range.mpr (mem_filter.mp h).2)
    have h : (↑((range j).filter (fun i => i < x.1)).card:ℝ) ≤ x.1 := by exact_mod_cast p
    nlinarith [Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) x.1]
  apply (sum_le_sum k).trans
  rw [←mul_sum,W]
  linarith [Nat.cast_nonneg (α:=ℝ) m.failures.card]

theorem delay_bound (b : 4 ≤ B) (t : 1 ≤ β) (j : ℕ) :
    (Nets.delay (fun i => (m.active β B i).card) j:ℝ) ≤ 2*m.W := by
  let P := m.active β B
  have a : Monotone P := m.monotone (by linarith)
  have k := Nets.delay_id (p:=fun i => (P i).card) (fun _ _ e => card_le_card (a e)) j
  have g (i) (hi : i ∈ range (j+1)) :
      (P j).card ≤ (P i).card + (m.waiting i).card := by
    have l := m.missing b t i j
    change (P j \ P i).card ≤ _ at l
    rw [card_sdiff_of_subset (a (Nat.le_of_lt_succ (mem_range.mp hi)))] at l
    omega
  have f := sum_le_sum g
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,←k] at f
  exact le_trans (by exact_mod_cast Nat.le_of_add_le_add_left f) (m.wait_total _)

end Marks
end SunHu.Defect

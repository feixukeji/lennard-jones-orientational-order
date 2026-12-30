import Order.TruncatedEnergy
import Order.BondTaylor

/-! Taylor agreement for the mobile part of the pair interaction.
Fixed-fixed terms, including every self term, cancel in the difference
of the two energies. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {x y : b.Space} {t l : ℝ} {a : Params} {v : Copies b}

def linearPairs (a : Params) (p : Period) (b : Record) (y : b.Space) (v : Copies b)
    (t : ℝ) : b.Space →L[ℝ] ℝ :=
  (2:ℝ)⁻¹ • ∑ e ∈ bonds p b y v t, linearBond a p b y v e

lemma cut_difference (w : Window) (p : Period) (b : Record) (y : b.Space)
    (v : Copies b) (t : ℝ) (x : b.Space) :
    cutEnergy w p b y v t x - cutEnergy w p b y v t y =
      (∑ e ∈ bonds p b y v t, (Gen.V w.m w.n ‖vectorAt p b x v e‖ -
        Gen.V w.m w.n ‖vectorAt p b y v e‖))/2 := by
  rw [cutEnergy,cutEnergy,← sub_div,← sum_sub_distrib]
  congr 1
  symm
  have sub : bonds p b y v t ⊆ kept p b y v t :=
    fun _ he => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.2.2⟩
  refine sum_subset sub ?_
  intro e he no
  have step : e.1 = e.2 ∨ ¬ mobile e := by
    by_cases eq : e.1 = e.2
    · exact Or.inl eq
    exact Or.inr fun h => no (mem_filter.mpr ⟨mem_univ _,eq,h,(mem_filter.mp he).2⟩)
  have eq : vectorAt p b x v e = vectorAt p b y v e := by
    rcases step with h|h
    · simp [vectorAt,h]
    rcases e with ⟨i|i,j|j⟩ <;> first | rfl | simp [mobile] at h
  rw [eq,sub_self]

lemma selected_taylor (mar : Margin a l)
    (card : (b.placed p y).card = b.fixed+b.free) (sep : separated p a.η (b.placed p y))
    (rel : b.rel p a.pairTol y x) (v : Copies b) (t : ℝ) :
    selected a p b y v t (√a.β • (x-y)) =
      a.β*(cutEnergy a.w p b y v t x - cutEnergy a.w p b y v t y -
        linearPairs a p b y v t (x-y)) := by
  have nz (e) (he : e ∈ bonds p b y v t) : vectorAt p b y v e ≠ 0 := by
    have apart := Record.apart_of_card card sep e.2 (mem_univ _) e.1 (mem_univ _)
      (mem_filter.mp he).2.1.symm
    exact norm_pos_iff.mp ((mar.eta.trans apart).trans_le (p.sep_le _ _ _))
  rw [cut_difference,linearPairs,smul_apply,smul_eq_mul,_root_.sum_apply,selected]
  simp_rw [← div_eq_inv_mul]
  rw [← sub_div,← sum_sub_distrib,← mul_div_assoc,mul_sum]
  exact congrArg (· / 2) (sum_congr rfl fun e he => bond_taylor mar.beta mar.tol e (nz e he) rel)

theorem true_pairs (mar : Margin a l) (ht : a.η ≤ t)
    (choice : Root.LiftChoice p b y v t) (hr : 8*t ≤ p.L)
    (card : (b.placed p y).card = b.fixed+b.free) (sy : separated p a.η (b.placed p y))
    (cx : (b.placed p x).card = b.fixed+b.free) (sep : separated p a.η (b.placed p x))
    (rel : b.rel p a.pairTol y x) :
    |selected a p b y v t (√a.β • (x-y)) -
      a.β*(p.energy a.w.m a.w.n (points (b.placed p x)) -
        p.energy a.w.m a.w.n (points (b.placed p y)) - linearPairs a p b y v t (x-y))| ≤
      a.β*(((b.fixed:ℝ)+b.free)*Swap.pairTail a.w a.η t) := by
  have same : b.rel p 0 y y := by intro i j s; simp
  have A := abs_le.mp (truncated_energy a.w mar.eta ht choice hr cx sep rel
    (mar.small.trans (by norm_num)))
  have B := abs_le.mp (truncated_energy a.w mar.eta ht choice hr card sy same (by norm_num))
  rw [selected_taylor mar card sy rel,← mul_sub,abs_mul,abs_of_pos mar.beta]
  apply mul_le_mul_of_nonneg_left _ mar.beta.le
  rw [abs_le]
  constructor <;> linarith only [A.1,A.2,B.1,B.2]

end Orient.Vib.Pinned

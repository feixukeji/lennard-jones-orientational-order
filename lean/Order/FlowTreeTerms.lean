import Orient.Thin.Prune
import Orient.Evo.Linear

/-! The parent maps in the tree sum act on occurrences, including when
two or more labels have the same position. -/
noncomputable section
open LJ Finset Function
open scoped Classical
namespace Orient.Evo

def flowTree (p : Period) (L : List Plane) :=
  tree p L.get (fun i : Fin L.length => (i,none))

namespace FlowTree
open Thin Thin.Cluster

variable {n : ℕ} {f : Fin n → Fin n}

def parents (n : ℕ) : Finset (Fin n → Fin n) :=
  univ.filter fun f => ∀ i, (i.val = 0 → f i = i) ∧ (f^[n] i).val = 0

lemma valid (hf : f ∈ parents n) (i : Fin n) :
    (i.val = 0 → f i = i) ∧ (f^[n] i).val = 0 := (mem_filter.mp hf).2 i

lemma exits (hf : f ∈ parents n) {a : Fin n} (ha : a.val = 0) :
    Exit f (univ.erase a) := by
  intro C sub ne
  by_contra! closed
  obtain ⟨i,hi⟩ := ne
  have iter (m : ℕ) : f^[m] i ∈ C := by
    induction m with
    | zero => exact hi
    | succ m ih => rw [iterate_succ_apply']; exact closed _ ih
  exact (mem_erase.mp (sub (iter n))).1 (Fin.ext ((valid hf i).2.trans ha.symm))

lemma has_map (n : ℕ) : (parents n).Nonempty := by
  cases n with
  | zero => exact ⟨id,mem_filter.mpr ⟨mem_univ _,fun i => Fin.elim0 i⟩⟩
  | succ n =>
    refine ⟨fun _ => 0,mem_filter.mpr ⟨mem_univ _,fun i => ⟨fun hi => Fin.ext hi.symm,?_⟩⟩⟩
    rw [iterate_succ_apply']
    rfl

def count : ℝ := 8^8

lemma count_one : 1 ≤ count := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8)

lemma card_parents (hn : n ≤ 8) : ((parents n).card : ℝ) ≤ count := by
  have c : (parents n).card ≤ n^n := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using card_le_univ (parents n)
  unfold count
  exact_mod_cast c.trans ((Nat.pow_le_pow_left hn n).trans (Nat.pow_le_pow_right (by decide) hn))

lemma sum_bound {g : (Fin n → Fin n) → ℝ} {B : ℝ} (hn : n ≤ 8) (hb : 0 ≤ B)
    (h : ∀ f ∈ parents n, g f ≤ B) : ∑ f ∈ parents n, g f ≤ count * B := by
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_parents hn) hb

lemma self (p : Period) (x : Plane) : K6 p x x = 1 := by
  have e : d p x x = 0 :=
    le_antisymm (by simpa using d_le p x x 0) (d_nonneg _ _ _)
  simp [K6,e]

def term (p : Period) (x : Fin n → Plane) (f : Fin n → Fin n) :=
  ∏ i, K6 p (x i) (x (f i))

lemma term_pos (p : Period) (x : Fin n → Plane) (f : Fin n → Fin n) : 0 < term p x f :=
  prod_pos fun _ _ => K6_pos _ _ _

lemma term_le (p : Period) (x : Fin n → Plane) (f : Fin n → Fin n) : term p x f ≤ 1 :=
  prod_le_one₀ (fun _ _ => (K6_pos _ _ _).le) (fun _ _ => K6_le_one _ _ _)

lemma expansion (p : Period) (L : List Plane) :
    flowTree p L = ∑ f ∈ parents L.length, term p L.get f := by
  unfold flowTree tree parents term
  rw [← sum_filter]
  refine sum_congr rfl fun g hg => prod_congr rfl fun i _ => ?_
  split
  next hi => rw [((mem_filter.mp hg).2 i).1 hi,self]
  rfl

lemma pos (p : Period) (L : List Plane) : 0 < flowTree p L := by
  rw [expansion]
  exact sum_pos (fun _ _ => term_pos _ _ _) (has_map _)

lemma upper (p : Period) {L : List Plane} (h : L.length ≤ 8) : flowTree p L ≤ count := by
  rw [expansion]
  simpa only [mul_one] using sum_bound (g := term p L.get) h zero_le_one
    (fun _ _ => term_le _ _ _)

lemma sum_terms (p : Period) {L : List Plane} (h : L.length ≤ 8) {B : ℝ} (hb : 0 ≤ B)
    (b : ∀ f ∈ parents L.length, term p L.get f ≤ B) : flowTree p L ≤ count * B := by
  rw [expansion]
  exact sum_bound h hb b

-- A non-root occurrence is independent of the choice of the first point.
def atIndex (L : List Plane) (z : Plane) : Fin (L.length+1) → Plane := (z::L).get

@[simp] lemma at_zero (L : List Plane) (z : Plane) : atIndex L z 0 = z := rfl

lemma at_ne {L : List Plane} {i : Fin (L.length+1)} (hi : i ≠ 0) (y z : Plane) :
    atIndex L y i = atIndex L z i ∧ atIndex L y i ∈ L := by
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ i => exact ⟨rfl,L.get_mem i⟩

end FlowTree
end Orient.Evo

import Order.FlowErasure
import Order.FlowProducts
import Order.FlowExponentDefs
import Order.FlowFarGerm
import Orient.Vib.Marks

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow
open Thin Concrete

variable {r : Run} {p : Period} {j k : ℕ} {z : Plane} {x : Args k}
  {L : List Plane} {l a b c : List (Op k)} {n : ℕ}

lemma single_tree (p : Period) (u : Plane) : flowTree p [u] = 1 := by
  unfold flowTree
  exact Vib.tree_one (p := p) [u].get (fun i : Fin 1 => (i,none))

lemma near_first (bn : 1 ≤ r.B₀ j) (rn : 1 ≤ (r.a.R j:ℝ)) (hz : z ∈ p.domain)
    {u : Plane} (near : sepDist p u z ≤ nearRadius r.a j) : 1 ≤ first r j p z u := by
  have k := Swap.K_large r.a
  have rp : 0 < nearRadius r.a j := by unfold nearRadius; positivity
  have lt : sepDist p z (p.wrap u) < 2*nearRadius r.a j := by
    rw [p.sep_symm,Far.sep_site hz]
    linarith
  obtain ⟨v,hv⟩ := exists_lt_of_ciInf_lt lt
  have close : Swap.Close p (p.wrap u) (2*nearRadius r.a j) z :=
    ⟨v,by rw [add_sub_right_comm]; exact hv.le⟩
  rw [first,ite_eq_left close]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (factor_one _) bn)
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (FlowTree.pos ..).le))

lemma group_of_near (bn : 1 ≤ r.B₀ j) (rn : 1 ≤ (r.a.R j:ℝ))
    (ne : L ≠ []) (len : L.length ≤ 7) (near : ∀ u ∈ L, sepDist p u z ≤ nearRadius r.a j) :
    1 ≤ group r j p z L := by
  induction L with
  | nil => contradiction
  | cons u L ih =>
    have a := near_group (L := [u]) bn rn (by simp) (by simp) (near u (by simp))
    rw [single_tree] at a
    have b : 1 ≤ group r j p z [u] := le_trans (by linarith) a
    by_cases e : L = []
    · rwa [e]
    have c := ih e (by simp at len; omega) fun v h => near v (List.mem_cons_of_mem _ h)
    exact (one_le_mul_of_one_le_of_one_le b c).trans (group_glue bn p z len (List.Perm.refl _))

-- A singleton pays the area of the near disc or the integrated far tail.
-- In higher orders all subwords use the common, multiplicative tree bound.
def allowance (r : Run) (j : ℕ) (p : Period) (z : Plane) (n : ℕ) (x : Args k)
    (l : List (Op k)) :=
  if l = [] then 1 else if n = 1 then price r j p z (positions x l)
    else group r j p z (positions x l)

lemma allowance_nn (bn : 1 ≤ r.B₀ j) (p : Period) (z : Plane) (n : ℕ) (x : Args k)
    (l : List (Op k)) : 0 ≤ allowance r j p z n x l := by
  unfold allowance
  split
  · exact zero_le_one
  split
  · exact price_nn _ _ _ _ _ bn
  exact group_nn _ _ _ _ _ bn

lemma allowance_eq (r : Run) (j : ℕ) (p : Period) (z : Plane) (x : Args k)
    (l : List (Op k)) (pos : 1 ≤ l.length) :
    allowance r j p z l.length x l = price r j p z (positions x l) := by
  rw [allowance,ite_eq_right (List.length_pos_iff.mp pos)]
  split
  · rfl
  rename_i ne
  unfold price
  split
  · rename_i u e
    have := congrArg List.length e
    simp [positions,ne] at this
  rfl

lemma allowance_glue (bn : 1 ≤ r.B₀ j) (p : Period) (z : Plane) (x : Args k)
    (small : c.length ≤ n) (len : n ≤ 7) (na : a ≠ []) (nb : b ≠ [])
    (perm : c.Perm (a++b)) :
    allowance r j p z n x a * allowance r j p z n x b ≤ allowance r j p z n x c := by
  have e := perm.length_eq
  rw [List.length_append] at e
  have ha := List.length_pos_iff.mpr na
  have hb := List.length_pos_iff.mpr nb
  have nc := List.length_pos_iff.mp (show 0 < c.length by omega)
  simp only [allowance,ite_eq_right na,ite_eq_right nb,ite_eq_right nc,
    ite_eq_right (show n ≠ 1 by omega)]
  exact group_glue bn p z (by simpa [positions] using small.trans len)
    (by simpa only [positions,List.map_append] using perm.map (fun o => x o.1))

lemma near_allowance (bn : 1 ≤ r.B₀ j) (rn : 1 ≤ (r.a.R j:ℝ)) (hz : z ∈ p.domain)
    (small : l.length ≤ n) (len : n ≤ 7)
    (near : ∀ o ∈ l, ¬ outer r j p z x o.1) : 1 ≤ allowance r j p z n x l := by
  rw [allowance]
  split
  · exact le_rfl
  rename_i ne
  have pos := List.length_pos_iff.mpr ne
  split
  · rename_i eq
    obtain ⟨o,rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by omega)
    exact near_first bn rn hz (not_lt.mp (near o (by simp)))
  refine group_of_near bn rn (by simpa [positions]) (by simpa [positions] using small.trans len) ?_
  intro u hu
  obtain ⟨o,h,rfl⟩ := List.mem_map.mp hu
  exact not_lt.mp (near o h)

lemma pay_near (bn : 1 ≤ r.B₀ j) (rn : 1 ≤ (r.a.R j:ℝ)) (hz : z ∈ p.domain)
    (len : l.length ≤ 7) (nb : b ≠ []) (perm : l.Perm (a++b))
    (near : ∀ o ∈ b, ¬ outer r j p z x o.1) :
    allowance r j p z l.length x a ≤ allowance r j p z l.length x l := by
  have e := perm.length_eq
  rw [List.length_append] at e
  by_cases na : a = []
  · rw [na,allowance,ite_eq_left rfl]
    exact near_allowance bn rn hz le_rfl len fun o h =>
      near o (by simpa [na] using perm.mem_iff.mp h)
  exact (le_mul_of_one_le_right (allowance_nn bn p z _ x a)
    (near_allowance bn rn hz (by omega) len near)).trans (allowance_glue bn p z x le_rfl len na nb perm)

lemma within_allowance {v : ℝ} (r : Run) (j : ℕ) (p : Period) (z : Plane) (x : Args k)
    (n : ℕ) (ne : l ≠ []) (h : v ≤ group r j p z (positions x l) ∧
      v ≤ price r j p z (positions x l)) : v ≤ allowance r j p z n x l := by
  rw [allowance,ite_eq_right ne]
  split
  · exact h.2
  exact h.1

end Orient.Evo.Flow

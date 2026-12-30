import Order.FlowBudget
import Order.FlowSourcesDefs

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.Flow
open Thin

variable {r : Run} {j k : ℕ} {p : Period} {z : Plane} {x : Args k}
  {σ : Fin k → Bits} {l : List (Op k)} {f : SectorFn k}
  {P t sign D W : ℝ} {I : Finset (Fin k)}

def farSet (r : Run) (j : ℕ) (p : Period) (z : Plane) (x : Args k) (l : List (Op k)) :=
  (deletions l).filter (outer r j p z x)

def topControl (r : Run) (j : ℕ) (p : Period) (t : ℝ) (x : Args k) (σ : Fin k → Bits)
    (I : Finset (Fin k)) (l : List (Op k)) (D sign : ℝ) :=
  l.length = 7 → I = Finset.univ ∧ ∃ S : ℝ, 0 ≤ S ∧ periodOp r p (r.flow j t) 7 S ∧
    D = gap r j p t x σ l S sign

lemma gap_nonnegative (hx : x ∈ SectorSpace.domain r p k) (hl : legal l) (len : l.length = 7)
    {S : ℝ} (hs : periodOp r p (r.flow j t) 7 S) (sgn : |sign| = 1)
    (σ : Fin k → Bits) : 0 ≤ gap r j p t x σ l S sign := by
  have bound : periodOp r p (r.flow j t) l.length S := by rw [len]; exact hs
  have b := bound k x σ l.get ⟨hx,hl⟩
  have e : (List.ofFn fun i => x (l.get i).1) = positions x l := by
    rw [show (List.ofFn fun i => x (l.get i).1) =
      (List.ofFn l.get).map (fun o => x o.1) by rw [List.map_ofFn]; rfl,List.ofFn_get]
    rfl
  rw [Restrict.tree_positions,e,List.ofFn_get] at b
  exact sub_nonneg.mpr ((sign_le sgn).trans b)

def cutBudget (r : Run) (j : ℕ) (p : Period) (t : ℝ) (z : Plane) (x : Args k)
    (σ : Fin k → Bits) (l : List (Op k)) (f : SectorFn k) (P W : ℝ) :=
  ∀ (I : Finset (Fin k)), Finset.univ \ I ⊆ deletions l →
    ∀ m : List (Op k), m.Sublist l → retainedWord (farSet r j p z x l) m →
    ∀ D sign : ℝ, 0 ≤ D → |sign| = 1 → topControl r j p t x σ I m D sign →
      sign * mixed m (fun y B => f y (vertex I (farSet r j p z x l) B)) x Finset.univ ≤
        P * W * (allowance r j p z l.length x m + D)

lemma apply_cuts (bn : 1 ≤ r.B₀ j) (rn : 1 ≤ (r.a.R j:ℝ)) (hz : z ∈ p.domain)
    (hx : x ∈ SectorSpace.domain r p k) (lo : 1 ≤ l.length) (hi : l.length ≤ 7)
    (sm : SmoothOn 7 (SectorSpace.domain r p k) f) (hp : 1 ≤ P) (hw : 0 ≤ W)
    (cost : cutBudget r j p t z x σ l f P W)
    (hd : 0 ≤ D) (sgn : |sign| = 1) (top : topControl r j p t x σ Finset.univ l D sign) :
    sign * mixed l f x Finset.univ ≤ (2^7*P) * W * (price r j p z (positions x l)+D) := by
  let F := farSet r j p z x l
  have total := price_nn r j p z (positions x l) bn
  by_cases keep : retainedWord F l
  · have e := cost Finset.univ (by simp) l (List.Sublist.refl _) keep D sign hd sgn top
    rw [vertex_top keep,allowance_eq r j p z x l lo] at e
    exact e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by norm_num)) hw) (add_nonneg total hd))
  have ok (i) (m : (i,none) ∈ l) (out : i ∉ F) : ¬ outer r j p z x i :=
    fun h => out (Finset.mem_filter.mpr ⟨deletion_mem.mpr m,h⟩)
  obtain ⟨m,a,I,sub,perm,active,near,miss,le⟩ := expand_near (F := F)
    (SectorSpace.domain_open r p k) hx (sm.lower hi) (fun i => ¬ outer r j p z x i) ok
  have ne : a ≠ [] := by
    intro eq
    have e := perm.length_eq
    rw [eq,List.append_nil] at e
    exact keep (sub.eq_of_length e.symm ▸ active)
  have small : m.length ≤ 6 := by
    have e := perm.length_eq
    rw [List.length_append] at e
    have := List.length_pos_iff.mpr ne
    omega
  have localCost : |mixed m f x I| ≤ P * W * allowance r j p z l.length x m := by
    apply signs
    intro d hd'
    have b := cost I miss m sub active 0 d le_rfl hd' (fun h => by omega)
    rw [vertex_top active,add_zero] at b
    exact b
  have pm := pay_near bn rn hz hi ne perm near
  rw [allowance_eq r j p z x l lo] at pm
  refine (sign_le sgn).trans (le.trans ?_)
  calc
    _ ≤ 2^7 * (P * W * (price r j p z (positions x l)+D)) := by
      refine mul_le_mul (pow_le_pow_right₀ (by norm_num) hi) (localCost.trans ?_)
        (abs_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (pm.trans (le_add_of_nonneg_right hd)) (by positivity)
    _ = _ := by ring

end Orient.Evo.Flow

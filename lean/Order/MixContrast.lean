import Order.MiddleLoad
import Orient.Swap.Loc.Gradient
import Orient.Swap.Loc.Symmetry

/-! Work at an actual maximum of the displacement error in a single
test. The telescoping side sums in the cell gradients supply the
factor inverse to the square root of its scale. -/
noncomputable section
open LJ LJ.Local Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

variable {a : Params} {j : ℕ}

private lemma pack_mul (t : ℝ) (x : Plane × Plane) : pack (t • x) = t • pack x := by
  ext1 i
  fin_cases i <;> rfl

lemma argument_smul (i : Index a j) (t : ℝ) (X : Patch) :
    argument a j i (t • X) = t • argument a j i X := by
  let b := (indices a j).get i
  let u := fun v => common (a.R j) X (b.root+v)
  have scaled : (fun v => common (a.R j) (t • X) (b.root+v)) = t • u := by
    funext v
    simp only [u,common,Run.mask,Pi.smul_apply]
    split <;> simp
  have lam : b.fn (t • u) = t • b.fn u := by
    have f : b.fn ∈ tests (2^b.level) := (index_spec i).2.2.2
    have z : b.fn 0 = 0 := by
      have e := test_add f 0 0
      rw [zero_add] at e
      exact add_left_cancel (e.symm.trans (add_zero _).symm)
    simpa only [zero_add,z] using Vib.Mod.test_linear f 0 u t
  change b.eval a j (t • X) = t • b.eval a j X
  rw [Test.eval,Test.eval,scaled,lam,pack_mul,smul_comm]

lemma argument_sub (i : Index a j) (X Y : Patch) :
    argument a j i (X-Y) = argument a j i X-argument a j i Y := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ Y,argument_add,argument_smul,neg_one_smul,sub_eq_add_neg]

lemma argument_max (hb : 0 < a.b) (ht : 0 < a.β) (i : Index a j) (X : Patch) :
    let t := (indices a j).get i
    let s := 2^t.level
    ∃ u, hex u ≤ 4*s ∧
      ‖argument a j i X‖ ≤ 16*‖X (t.root+u)‖/(a.b*√a.β*√(s:ℝ)) := by
  intro t s
  have p : 0 < s := by unfold s; positivity
  have zero : (0:Lattice) ∈ Concrete.ball (4*s) := ball_mem.mpr (by simp [hex,rad])
  obtain ⟨u,hu,largest⟩ := Finset.exists_max_image (Concrete.ball (4*s))
    (fun v => ‖X (t.root+v)‖) ⟨0,zero⟩
  refine ⟨u,ball_mem.mp hu,?_⟩
  let D := ‖X (t.root+u)‖
  let Y := fun b => common (a.R j) X (t.root+b)
  have upper (b) (m : hex b ≤ 4*s) : ‖Y b‖ ≤ D := by
    unfold Y common Run.mask
    split
    · exact largest b (ball_mem.mpr m)
    rw [norm_zero]; exact norm_nonneg _
  have mem : t.fn ∈ tests s := (index_spec i).2.2.2
  have step := contrast_le p (norm_nonneg _) upper mem
  change ‖(√((2:ℝ)^t.level)/(a.b*√a.β)) • pack (t.fn Y)‖ ≤ 16*D/(a.b*√a.β*√(s:ℝ))
  rw [show (2:ℝ)^t.level = s by unfold s; push_cast; rfl,norm_smul,
    Real.norm_of_nonneg (by positivity),pack_norm]
  refine (mul_le_mul_of_nonneg_left step (by positivity)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt (by positivity)]

theorem mixing_error (hb : 0 < a.b) (ht : 0 < a.β) (i : Index a j) (X Y : Patch)
    (P : Patch) (b : Lattice → ℝ) (blend : ∀ v, P v = b v • X v + (1-b v) • Y v) (r : ℝ) :
    let t := (indices a j).get i
    let s := 2^t.level
    ∃ u, hex u ≤ 4*s ∧
      ‖argument a j i P-(r • argument a j i X+(1-r) • argument a j i Y)‖ ≤
        16*(|b (t.root+u)-r| * ‖X (t.root+u)-Y (t.root+u)‖)/(a.b*√a.β*√(s:ℝ)) := by
  intro t s
  let Z := P-(r • X + (1-r) • Y)
  obtain ⟨u,m,h⟩ := argument_max hb ht i Z
  have e (v) : Z v = (b v-r) • (X v-Y v) := by
    simp only [Z,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,blend]
    module
  rw [e,norm_smul,Real.norm_eq_abs] at h
  refine ⟨u,m,?_⟩
  unfold Z at h
  rw [argument_sub,argument_add,argument_smul,argument_smul] at h
  exact h

end Orient.Swap.Str

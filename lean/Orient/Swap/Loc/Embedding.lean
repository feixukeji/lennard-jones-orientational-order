import Orient.Swap.Loc.Completion
import Orient.Swap.Loc.Representative

/-! A product of independent discs for every positive preliminary channel. -/
noncomputable section
open LJ Set Filter Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {j : ℕ} {l : ℕ → ℝ} {p : Period} {ν : Channel} {B : Cloud}
  {F : Patch} {v : Lattice} {R : ℕ}

lemma box_inside (r : 0 < R) : v ∈ Concrete.box (5*R-1) ↔ rad v < 5*R := by
  simp only [Concrete.box,Finset.mem_product,Finset.mem_Icc,rad]
  omega

lemma box_count (r : 1000 ≤ R) : (Concrete.box (5*R-1)).card ≤ R^3 := by
  rw [Concrete.box,Finset.card_product,Int.card_Icc]
  calc
    _ ≤ 10*R*(10*R) := Nat.mul_le_mul (by omega) (by omega)
    _ = R^2*100 := by ring
    _ ≤ R^3 := by rw [pow_succ _ 2]; gcongr; omega

namespace Source
variable (h : Source a j l p ν B F)
include h

lemma ball_at (hv : rad v < 5*a.R j) :
    ∃ c : Plane, ∀ y ∈ Metric.ball c (((a.R j:ℝ)^10)⁻¹),
      y ∈ p.domain ∧ ‖liftAt p ν.1 y-fillPatch (a.R j) (fitted a j l p ν) F v‖ ≤
        1/(a.R j:ℝ)^2 := by
  let R := (a.R j:ℝ)
  let Z := fillPatch (a.R j) (fitted a j l p ν) F
  have r : 1000 ≤ R := h.big
  have rp : 0 < R := by linarith
  have b : 7*(R^10)⁻¹ ≤ 1/R^2 := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right (show 7 ≤ R by linarith) (sq_nonneg R)).trans
      ((pow_succ' R 2).symm.le.trans (pow_le_pow_right₀ (by linarith) (by decide)))
  have hl : 6*(R^10)⁻¹ ≤ p.L := by
    have g := (mul_le_mul_of_nonneg_right (K_large a) rp.le)
    have len : 48*K₀ a*R ≤ p.L := h.long
    have u : 1/R^2 ≤ 1 := h.err_unit
    linarith [inv_nonneg.mpr (pow_nonneg rp.le 10)]
  obtain ⟨c,d,t⟩ := representative p (Z v) (by positivity) hl
  refine ⟨c,fun y hy => ?_⟩
  obtain ⟨dom,near⟩ := t _ hy
  have inc : ‖Z v-ν.1‖+2*l j ≤ p.L/8 :=
    h.long_center (v := v) (by omega) (h.filled_near h.self_perturbed (by omega))
  have small : 1/R^2 ≤ l j/10000 := h.err_small
  have e := centered (p := p) (z := ν.1) (x := y) d (by
    linarith [h.size.pos,norm_sub_le_norm_sub_add_norm_sub (y+p.shift d) (Z v) ν.1])
  exact ⟨dom,by rw [e]; exact near.trans b⟩

theorem embedding : EmbeddedFill a l j p ν F := by
  let I := Concrete.box (5*a.R j-1)
  let f := I.equivFin
  let Z := fillPatch (a.R j) (fitted a j l p ν) F
  choose c hc using fun i : I => h.ball_at ((box_inside h.rp).mp i.property)
  refine ⟨I.card,fun i => c (f.symm i),box_count h.size.big,fun y hy => ?_⟩
  have test (i : I) : y (f i) ∈ p.domain ∧
      ‖liftAt p ν.1 (y (f i))-Z i.val‖ ≤ 1/(a.R j:ℝ)^2 :=
    hc i _ (by simpa only [Equiv.symm_apply_apply] using hy (f i))
  let Y : Patch := fun w => if h : w ∈ I then liftAt p ν.1 (y (f ⟨w,h⟩)) else Z w
  have pert : Perturbed a j l p ν F Y := by
    constructor
    · intro v hv
      have out : v ∉ I := fun e => hv.not_gt ((box_inside h.rp).mp e)
      exact (dite_eq_right out).trans (h.self_perturbed.1 _ hv)
    intro w
    change ‖Y w-Z w‖ ≤ _
    unfold Y
    split
    next mem => exact (test ⟨w,mem⟩).2
    rw [sub_self,norm_zero]
    positivity
  apply h.disc_witness pert
  constructor
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    let u := f.symm i
    have e : f u = i := f.apply_symm_apply _
    refine ⟨e ▸ (test u).1,rfl,u.val,(box_inside h.rp).mp u.property,?_⟩
    rw [show Y u.val = liftAt p ν.1 (y (f u)) from dite_eq_left u.property,e]
  intro w hw
  let u : I := ⟨w,(box_inside h.rp).mpr hw⟩
  exact ⟨_,Finset.mem_image.mpr ⟨f u,Finset.mem_univ _,rfl⟩,dite_eq_left u.property⟩

end Source
end Orient.Swap

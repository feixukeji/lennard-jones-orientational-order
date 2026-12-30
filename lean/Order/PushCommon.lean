import Order.ProtectedBits
import Order.HardLog
import Orient.Evo.Dyn.Push

/-! The exterior factor in the jump identity can vanish. Only the
strictly positive hard factors on separated clouds are logged. -/
noncomputable section
open LJ Real Set
open scoped Classical ENNReal
namespace Orient.Evo.Dyn
open Concrete

variable {r : Run} {p : Period} {j : ℕ} {C A D : Cloud} {ν : Channel}

private lemma step_strict {s : ℝ} (hs : 0 < s) : 0 < step01 s := by
  unfold step01 stepFn
  rw [ite_eq_left hs]
  split <;> positivity

private lemma hard_strict {η : ℝ} (hp : 0 < η) (sep : separated p η A) :
    0 < hardFactor η p A :=
  Real.sqrt_pos.mpr (Finset.prod_pos fun _ hx => Finset.prod_pos fun _ hy =>
    step_strict (div_pos (sub_pos.mpr (sep _ hx _ (Finset.mem_of_mem_erase hy)
      (Finset.ne_of_mem_erase hy).symm)) hp))

lemma hard_cross (hp : 0 < r.a.η) (sep : separated p r.a.η (C ∪ A)) (dis : Disjoint C A) :
    hardFactor r.a.η p (C ∪ A) = hardFactor r.a.η p C * r.crossFactor p C A := by
  have h := hard_strict hp sep
  have c := hard_strict (p := p) (A := C) hp (fun _ hx _ hy =>
    sep _ (Finset.mem_union_left _ hx) _ (Finset.mem_union_left _ hy))
  have a : 0 < r.crossFactor p C A := by
    refine mul_pos (hard_strict hp fun _ hx _ hy =>
      sep _ (Finset.mem_union_right _ hx) _ (Finset.mem_union_right _ hy)) ?_
    refine Finset.prod_pos fun x hx => Finset.prod_pos fun y hy =>
      step_strict (div_pos (sub_pos.mpr (sep _ (Finset.mem_union_right _ hx) _
        (Finset.mem_union_left _ hy) ?_)) hp)
    exact fun eq => Finset.disjoint_left.mp dis hy (eq ▸ hx)
  apply Real.log_injOn_pos h (mul_pos c a)
  rw [Real.log_mul c.ne' a.ne',Swap.End.cross_log dis a.ne',Swap.End.hard_log h.ne',
    Swap.End.hard_log c.ne']
  ring

def outsideMass (r : Run) (j : ℕ) (p : Period) (ν : Channel) :=
  let C := ν.2.1
  exp (r.chem j p C) * hardFactor r.a.η p C * r.bits j p C (C \ r.retained j p ν)

def movingPart (r : Run) (j : ℕ) (p : Period) (t : ℝ) (X : Cloud) :=
  -r.a.β*p.energy r.a.w.m r.a.w.n (points X) + r.flow j t p X

variable {a : Params} {U : Correction} {B : Cloud}

theorem factor_current (hp : 0 < a.η) (prot : Swap.Protected (run a U) j p)
    (old : 0 < (run a U).old j p ν B) (ok : (run a U).sectorOK j p (ν.2.1 ∪ A))
    (dis : Disjoint ν.2.1 A) (poly : ∀ y ∈ A, y.1 ∈ (run a U).polygon j p ν) (t : ℝ) :
    let r := run a U
    let X := ν.2.1 ∪ A
    current r j p t X = ENNReal.ofReal (outsideMass r j p ν) * ENNReal.ofReal (r.gamma j p ν A) *
      ENNReal.ofReal (exp (movingPart r j p t X - t*r.exitRate j p X)) := by
  intro r X
  let C := ν.2.1
  let I := r.retained j p ν
  have sub : I ⊆ C := Finset.filter_subset _ _
  have decomp : (C \ I) ∪ (A ∪ I) = X := by
    rw [Finset.union_comm A,← Finset.union_assoc,Finset.sdiff_union_of_subset sub]
  have apart : Disjoint (C \ I) (A ∪ I) := Finset.disjoint_union_right.mpr
    ⟨dis.mono_left Finset.sdiff_subset,Finset.sdiff_disjoint⟩
  have bits : r.bits j p X X = r.bits j p C (C \ I) * r.bits j p X (A ∪ I) := by
    conv_lhs => arg 5; rw [← decomp]
    unfold Run.bits
    rw [Finset.prod_union apart]
    exact congrArg (· * r.bits j p X (A ∪ I)) (prot ν B old A poly)
  have nn : 0 ≤ r.gamma j p ν A := (Swap.gamma_range (a := a) (U := U) j p ν A).1
  have h : hardFactor r.a.η p X = hardFactor r.a.η p C * r.crossFactor p C A :=
    hard_cross hp ok.1 dis
  rw [current,ite_eq_left ok,← ENNReal.ofReal_mul' nn,← ENNReal.ofReal_mul' (exp_pos _).le]
  apply congrArg ENNReal.ofReal
  have g : r.gamma j p ν A = exp (r.chem j p X-r.chem j p C) * r.crossFactor p C A *
      r.bits j p X (A ∪ I) := ite_eq_left ⟨ok.1,dis⟩
  rw [Run.W,bits,h,g]
  change _ = exp (r.chem j p C) * hardFactor r.a.η p C * r.bits j p C (C \ I) * _ * _
  rw [show r.chem j p X + r.smooth j p X =
      r.chem j p C + (r.chem j p X-r.chem j p C) + (movingPart r j p t X-t*r.exitRate j p X) -
        (-t*r.exitRate j p X+r.flow j t p X-r.U j p X) by unfold movingPart Run.smooth; ring,
    Real.exp_sub,Real.exp_add,Real.exp_add]
  field_simp

end Orient.Evo.Dyn

import Order.IdealBits
import Orient.Design.Closure

/-! On the whole finite support of the convex energy, the prescribed
ideal weight agrees with the physical all-zero-bit weight up to the
two truncation errors. No selection or pin occurs in this comparison. -/
noncomputable section
open LJ LJ.Local Set Real
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Evo.Low
open Concrete

theorem ideal_log {a : Params} {U : Correction} {j : ℕ} {q : Period}
    (num : Numeric a) (v : a.Valid) (c : a.Cold) (sm : Small a)
    (fine : Fine a) (tail : TailSmall a) (sc : Scales a) (av : Available a)
    (input : (run a U).Input j) (s : (run a U).Spaced j)
    (ref : (run a U).reference j q) (it : Rec.Fibre.Interior a)
    (u : Field (a.M j))
    (nn : 0 ≤ smoothEnergy a ((run a U).zeroBit j) ((run a U).spacing j) u)
    (fin : (run a U).complete j ((run a U).spacing j) (a.M j) u ≠ ⊤) (x : Plane) :
    let r := run a U
    let X := physical q (placeField r j q u x)
    separated q a.η X ∧ 0 < r.W j q X ∧
      |crystalLog r j u - log (r.W j q X)| ≤ seamError a (a.M j) := by
  intro r X
  have hr : 0 < r.a.R j := Nat.pos_of_ne_zero fun e => by
    have pos := q.pos
    rw [show q.L = r.a.M j * r.spacing j from ref,Params.M,e] at pos
    simp at pos
  let inst : NeZero (r.a.M j) := ⟨by unfold Params.M; positivity⟩
  let _ : NeZero (a.M j) := inst
  have en : r.complete j (r.spacing j) (r.a.M j) u =
      ENNReal.ofReal (smoothEnergy a (r.zeroBit j) (r.spacing j) u) + cost r j u := rfl
  have cv : convexEnergy a (r.zeroBit j) (a.topBit j) (r.spacing j) (r.a.M j) u ≠ ⊤ := fin
  have edge := edges v.2.2.2.2.2.2.2.1 c.1 cv
  obtain ⟨sep,hard,card⟩ := seam_support (r := r) v c sm s ref edge x
  have ag := agreement (r := r) v c sm fine s ref rfl rfl rfl
    (smooth_agreement v c num sm fine tail sc av input s ref rfl rfl)
  obtain ⟨_,trig,perm⟩ := ag u fin x sep hard card
  have exits (i) (hi : i < j) : r.exitRate i q X = 0 := by
    refine exit_zero a U ?_ (trig i hi)
    intro z hz
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
    rfl
  have wallFin : cost r j u ≠ ⊤ := (ENNReal.add_ne_top.mp (en ▸ fin)).2
  have bits : r.bits j q X X = exp (-(cost r j u).toReal) :=
    ideal_bits wallFin card (fun i k hk => ideal_gate v c sm fine s ref it rfl edge x i hk) perm
  have weight : r.W j q X = exp (r.chem j q X + r.smooth j q X - (cost r j u).toReal) := by
    rw [Run.W,bits,show hardFactor r.a.η q X = 1 from hard,mul_one,← exp_add,sub_eq_add_neg]
  refine ⟨sep,weight.symm ▸ exp_pos _,?_⟩
  have hb : a.budget j ≤ 1 := (budget_le (a := a) v.2.2.2.2.2.2.2.2.2.2.1 j).2.trans num.reserve
  have h := ideal_smooth (r := r) v c sm fine s tail ref sc input
    (reference_minL av s ref) hb rfl edge x card
  unfold crystalLog
  change |(r.a.M j:ℝ)^2 * (r.a.β*(r.a.μ-LJ.Exp.eT r.a.w.m r.a.w.n (r.tRef j)) +
      r.site (r.zeroBit j) (r.spacing j)) - (r.complete j (r.spacing j) (r.a.M j) u).toReal -
      log (r.W j q X)| ≤ _
  have nonneg : 0 ≤ smoothEnergy a (r.zeroBit j) (r.spacing j) u := nn
  rw [weight,log_exp,en,ENNReal.toReal_add ENNReal.ofReal_ne_top wallFin,
    ENNReal.toReal_ofReal nonneg,Run.chem,Finset.sum_eq_zero (fun k m => exits k (Finset.mem_range.mp m)),
    show X.card = r.a.M j ^ 2 from card,Nat.cast_pow]
  change |(r.a.M j:ℝ)^2*(r.a.β*(r.a.μ-LJ.Exp.eT r.a.w.m r.a.w.n (r.tRef j))+
      r.site (r.zeroBit j) (r.spacing j)) -
    (smoothEnergy r.a (r.zeroBit j) (r.spacing j) u + (cost r j u).toReal) -
      (r.a.β*r.a.μ*(r.a.M j:ℝ)^2 - 0 + r.smooth j q X - (cost r j u).toReal)| ≤ _
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  unfold X
  ring!

end Orient.Evo.Low

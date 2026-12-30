import Order.VolumeRatesBits
import Order.VolumeRatesHard

/-! On a selected channel both views have valid geometry. This permits
comparison of chemical increments, the full gamma, and the local energy. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Evo.Volume.Rates
open Concrete Swap.End

structure Scene (a : Params) (j : ℕ) (p q : Period) (z : Plane) (e : Plane ≃ᵢ Plane)
    (b : Bool) (C A : Cloud) (f : Patch) : Prop where
  orient : handed e b
  hz : z ∈ p.domain
  hw : e z ∈ q.domain
  hp : room p z (C ∪ A)
  hq : room q z (C ∪ A)
  label : f ∈ labels a j C

structure Active (a : Params) (j : ℕ) (p q : Period) (z : Plane) (e : Plane ≃ᵢ Plane)
    (b : Bool) (C A : Cloud) (f : Patch) : Prop extends Scene a j p q z e b C A f where
  left : FlowLocal.Selected a j p z (down p C) (down p A) (repLabel a j p f)
  right : FlowLocal.Selected a j q (e z) (down q (act e C)) (down q (act e A))
    (repLabel a j q (twist a j e b f))

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {z : Plane}
  {C A D : Cloud} {e : Plane ≃ᵢ Plane} {b : Bool} {f : Patch}

lemma Scene.src (s : Scene a j p q z e b C A f) : Placed p z (C ∪ A) := placed s.hz s.hp

lemma Scene.dst (s : Scene a j p q z e b C A f) : Placed q (e z) (act e (C ∪ A)) :=
  placed s.hw ((Aligned.room_act e).mpr s.hq)

lemma Scene.weight_eq (s : Scene a j p q z e b C A f) (d : Data a U j p q) (o : Bool) :
    Concrete.weight a (run a U).spacing j p (Volume.view a j p z C f) (down p A) o =
      Concrete.weight a (run a U).spacing j q
        (Volume.view a j q (e z) (act e C) (twist a j e b f)) (down q (act e A)) o :=
  d.select j le_rfl e b s.orient z C A s.src s.dst f s.label o

lemma Scene.activate (s : Scene a j p q z e b C A f) (d : Data a U j p q) {o : Bool}
    (on' : Concrete.weight a (run a U).spacing j p (Volume.view a j p z C f) (down p A) o ≠ 0) :
    Active a j p q z e b C A f := by
  have onQ := (s.weight_eq d o).symm.trans_ne on'
  unfold Volume.view at on' onQ
  exact ⟨s,d.left.selected on',d.right.selected onQ⟩

lemma Scene.refill_eq (s : Scene a j p q z e b C A f) (d : Data a U j p q) :
    let r := run a U
    r.refill j p (Volume.view a j p z C f) (down p A) =
      r.refill j q (Volume.view a j q (e z) (act e C) (twist a j e b f)) (down q (act e A)) :=
  s.weight_eq d false

lemma Scene.of_refill (s : Scene a j p q z e b C A f) (d : Data a U j p q)
    (on' : (run a U).refill j p (Volume.view a j p z C f) (down p A) ≠ 0) :
    Active a j p q z e b C A f := s.activate d (o := false) on'

lemma Scene.of_old (s : Scene a j p q z e b C A f) (d : Data a U j p q)
    (on' : (run a U).old j p (Volume.view a j p z C f) (down p A) ≠ 0) :
    Active a j p q z e b C A f := by
  change Concrete.old a (run a U).spacing j p (Volume.view a j p z C f) (down p A) ≠ 0 at on'
  exact s.activate d (o := true) (div_ne_zero_iff.mp on').1

lemma Active.localH_eq (s : Active a j p q z e b C A f) (d : Data a U j p q) :
    let r := run a U
    r.localH j p (Volume.view a j p z C f) (down p A) =
      r.localH j q (Volume.view a j q (e z) (act e C) (twist a j e b f)) (down q (act e A)) := by
  have sep : separated none a.η (C ∪ A) := by
    apply s.toScene.src.plane
    rw [down_union]
    exact s.left.ok.sep
  have eq := Aligned.local_match (U := U) (e := e) (C := C) (A := A) d.left.valid
    (d.input.1 j le_rfl).1 d.left.pos s.toScene.src.2 s.toScene.dst.2 sep f (twist a j e b f)
  rw [channelAt,channelAt,p.fold_id s.hz,q.fold_id s.hw] at eq
  exact eq

private lemma chemical (r : Run) (j : ℕ) (p : Period) (dis : Disjoint C A) :
    r.chem j p (C ∪ A) - r.chem j p C = r.a.β*r.a.μ*A.card -
      ∑ i ∈ Finset.range j, (r.exitRate i p (C ∪ A) - r.exitRate i p C) := by
  rw [Run.chem,Run.chem,Finset.card_union_of_disjoint dis,Nat.cast_add,Finset.sum_sub_distrib]
  ring

lemma Active.chem_eq (s : Active a j p q z e b C A f) (d : Data a U j p q) :
    let r := run a U
    r.chem j p (down p C ∪ down p A) - r.chem j p (down p C) =
      r.chem j q (down q (act e C) ∪ down q (act e A)) - r.chem j q (down q (act e C)) := by
  intro r
  have pa := s.toScene.src.sub (C := A) Finset.subset_union_right
  have qa := s.toScene.dst.sub (act_sub e (show A ⊆ C ∪ A from Finset.subset_union_right))
  have card : (down p A).card = (down q (act e A)).card := by
    rw [down_rep,down_rep,Finset.card_image_of_injOn pa.injective,
      Finset.card_image_of_injOn qa.injective]
    exact (Finset.card_image_of_injective A (point_inj e)).symm
  rw [chemical r j p s.left.dis,chemical r j q s.right.dis,card]
  exact congrArg₂ (fun x y : ℝ => x-y) rfl (Finset.sum_congr rfl fun i hi =>
    exit_match d (Finset.mem_range.mp hi).le s.orient s.hp s.hq s.left s.right)

lemma Active.gamma_eq (s : Active a j p q z e b C A f) (d : Data a U j p q) :
    let r := run a U
    r.gamma j p (Volume.view a j p z C f) (down p A) =
      r.gamma j q (Volume.view a j q (e z) (act e C) (twist a j e b f)) (down q (act e A)) := by
  intro r
  have left : separated p r.a.η (down p C ∪ down p A) ∧ Disjoint (down p C) (down p A) :=
    ⟨s.left.ok.sep,s.left.dis⟩
  have right : separated q r.a.η (down q (act e C) ∪ down q (act e A)) ∧
      Disjoint (down q (act e C)) (down q (act e A)) := ⟨s.right.ok.sep,s.right.dis⟩
  rw [Run.gamma,Run.gamma]
  split
  case isFalse h => exact (h left).elim
  split
  case isFalse h => exact (h right).elim
  exact congrArg₂ (fun x y : ℝ => x*y) (congrArg₂ (fun x y : ℝ => x*y)
    (congrArg Real.exp (s.chem_eq d)) (cross_match d s.toScene.src s.toScene.dst))
    (roots_match d b s.hz s.hw s.hp s.hq s.label)

lemma Active.time_eq (s : Active a j p q z e b C A f) (u : Active a j p q z e b C D f)
    (d : Data a U j p q) :
    let r := run a U
    r.exitRate j p (down p C ∪ down p A) - r.exitRate j p (down p C ∪ down p D) =
      r.exitRate j q (down q (act e C) ∪ down q (act e A)) -
        r.exitRate j q (down q (act e C) ∪ down q (act e D)) := by
  simpa only [sub_sub_sub_cancel_right] using congrArg₂ (· - ·)
    (exit_match d le_rfl s.orient s.hp s.hq s.left s.right)
    (exit_match d le_rfl u.orient u.hp u.hq u.left u.right)

lemma Scene.density_eq (s : Scene a j p q z e b C A f) (d : Data a U j p q) :
    let r := run a U
    Swap.Jet.newDensity r j p (Volume.view a j p z C f) (down p A) =
      Swap.Jet.newDensity r j q (Volume.view a j q (e z) (act e C) (twist a j e b f))
        (down q (act e A)) := by
  intro r
  rw [Swap.Jet.newDensity,Swap.Jet.newDensity,← s.refill_eq d]
  by_cases off : (run a U).refill j p (Volume.view a j p z C f) (down p A) = 0
  · rw [off]; simp only [zero_mul]
  have on' := s.of_refill d off
  rw [on'.gamma_eq d,on'.localH_eq d]

end Orient.Evo.Volume.Rates

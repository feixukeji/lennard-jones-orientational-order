import Orient.Rec.Fibre.DataEvents
import Orient.Rec.Fibre.PinEvents

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {Ω ι α β : Type} [MeasurableSpace Ω]

lemma Disc.determined [Countable α] {f : Ω → α} (h : Disc f)
    {g : Ω → β} (t : ∀ x y, f x = f y → g x = g y) : Disc g := by
  intro b
  exact (h.test (fun z => ∃ y, f y = z ∧ g y = b)).cong fun x =>
    ⟨fun ⟨y,e,d⟩ => (t x y e.symm).trans d,fun e => ⟨_,rfl,e⟩⟩

lemma Family.sumNat {M : (Ω → α) → Prop} {s : Ω → Finset α} (h : Family M s)
    (e : Family.Compares M) (f : α → ℕ) (mf : ∀ a, M a → Disc fun x => f (a x)) :
    Disc fun x => ∑ a ∈ s x, f a := by
  apply h.eliminate (F := fun _ A => ∑ a ∈ A, f a) disc_glue (Disc.const _)
  intro a t ma ht ih
  exact disc_glue.split (ht.mem e ma) ih (((mf a ma).pair ih).map fun v => v.1+v.2)
    (fun _ e => by rw [Finset.insert_eq_of_mem e]) (fun _ e => Finset.sum_insert e)

namespace Labelled
variable {r : Run} {j : ℕ} {p : Period} {X : Ω → Cloud} {x : Ω → Plane}
  [Countable ι] (h : Labelled r j p X ι)
include h

lemma witnessM (m : Measurable x) (k : ℕ) :
    Disc fun u => witness r j p (X u) (x u) k := by
  let s := 2^k
  let Y (u) := Concrete.chart (support p (X u)) (spacingAt r j k) r.a.τ (x u) s
  have a : PatchM Y := h.chart m (h.scale_pos k) s
  let b := if k ≤ r.a.topBit j then r.a.b/2 else r.a.b
  have d := find_testM a s b
  have e := meas_glue.bind (g := fun u i => ((tests s)[i]?.getD 0) (Y u)) d fun i => get_testM a s i
  exact (h.firstM ((wrap p).comp (a (1,0)))).pair (d.pair (directionM e))

lemma detailsM (m : Measurable x) : Disc fun u => details r j p (X u) (x u) := by
  unfold details
  refine (h.firstM m).pair (((h.failuresM.mem eqM m).decide).pair ?_)
  apply Family.discrete
  apply Family.img
  · exact h.selectionsM.filter fun _ a => eqM _ _ a.1 m
  intro f a
  exact a.2.pair (disc_glue.bind (g := fun u k => witness r j p (X u) (x u) k)
    a.2 (h.witnessM m))

lemma marksM : Disc fun u => marks r j p (X u) := by
  let K := fun u => fixed r j p (X u)
  let g := fun u x => (ordinal p (r.a.M j) (K u) x,details r j p (X u) x)
  have e (u) : marks r j p (X u) = (K u).image (g u) := by
    conv_rhs => rhs; rw [← pins p (r.a.M j) (K u)]
    rw [Finset.image_image]
    exact Finset.image_congr fun i _ =>
      Prod.ext (ordinal_pin p (r.a.M j) (K u) i).symm rfl
  simp_rw [e]
  exact (h.fixedM.img (F := g) fun _ m => (ordinalM h.fixedM _ _ m).pair (h.detailsM m)).discrete

lemma labelsM : Disc fun u => labelSet r j p (X u) := by
  unfold labelSet
  dsimp only
  exact (h.entriesM.img fun _ a => a.1.pair (h.firstM ((wrap p).comp a.2))).discrete

lemma treeM (i : ℕ) : Disc fun u => (fixed r j p (X u)).image (Record.cellIndex p (2^i)) :=
  (h.fixedM.img fun _ m => cell_idx _ _ m).discrete

set_option maxHeartbeats 800000 in
lemma signatureM (γ : ℝ) : Disc fun u => signature r γ j p (X u) := by
  let g := fun u i => (i,(fixed r j p (X u)).image (Record.cellIndex p (2^i)))
  let I := Finset.range (Nat.clog 2 (r.a.M j)+1)
  have t : Disc fun u => I.image (g u) := ((Family.of_disc (Disc.const I)).img (F := g)
    fun _ m => disc_glue.bind (g := g) m fun i => (Disc.const i).pair (h.treeM i)).discrete
  exact (t.pair (h.marksM.pair (h.labelsM.pair (h.infoM γ)))).map Encodable.encode

omit h [Countable ι] in
lemma mismatch_eq {Y Z : Cloud} {γ} (e : signature r γ j p Y = signature r γ j p Z) :
    occupied r j p Y = occupied r j p Z ∧
      ∀ Q ∈ occupied r j p Z, (leafData r γ j p Y Q).2 = (leafData r γ j p Z Q).2 := by
  exact ⟨Finset.ext fun _ => ⟨fun m => (equal_leafData e m).1,fun m => (equal_leafData e.symm m).1⟩,
    fun _ m => congrArg Prod.snd (equal_leafData e.symm m).2.symm⟩

lemma wordM (γ : ℝ) : Disc fun u => word r γ j p (X u) := by
  apply (h.signatureM γ).determined
  intro u v t
  rw [word_frame,word_frame,Code.cost,Code.cost,t]

end Labelled
end Orient.Rec.Fibre

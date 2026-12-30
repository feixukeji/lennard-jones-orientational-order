import Order.OffsetStep
import Order.PinSpokes
import Order.CopyShift
import Order.SourceFrame
import Order.WallTurns

/-! Identify the labels in a frozen chart once, at the conditional mean.
The same choice of first spoke then works for every displacement. -/
noncomputable section
open LJ LJ.Local Real Finset Filter MeasureTheory
open scoped Classical ENNReal
namespace Orient.Vib.Pinned.Net
open Concrete Rec.Fibre

variable {b : Record} {p : Period} {y : b.Space} {l q u β τ : ℝ} {k : ℕ}

lemma wall_frame (G : Net b p y l q) (hq : q ≤ 1/2000) (fr : Frozen l u β τ)
    {i : Fin b.free} (ok : G.chartAt (G.root i) (8*2^k)) :
    Frame (support p (b.placed p y)) u (2^k) (G.wallPatch i) := by
  have eq (v : Lattice) (hv : v ∈ ball (4*2^k)) (h : Fin 6) :
      let e := move G.frame v (G.root i)
      fan (G.wallPatch i) v h - G.wallPatch i v =
        (G.fans e.1).v (e.2+h) - p.wrap (G.ext.layout.lift e.1) := by
    have low := in_ball.mp hv
    have high := in_ball.mp (step_mem hv h)
    have := one_le_pow₀ (n := k) (by decide : 1 ≤ (2:ℕ))
    rw [fan,wallPatch,wallPatch,add_sub_add_left_eq_sub]
    exact G.offset_step ok (by omega) h (by omega)
  refine ⟨fun v _ => G.support_of_wrap _ (G.wall_wrap i v),fun v hv => ?_,?_⟩
  · let e := move G.frame v (G.root i)
    exact frozen_spokes (G.fans e.1) fr ((G.tol _).trans hq) e.2 _ _ (eq v hv)
  intro v hv z hz ne close
  let e := move G.frame v (G.root i)
  apply frozen_full (G.fans e.1) fr e.2 _ _ (eq v hv) (G.wall_wrap i v) z _ ne close
  rw [lifted,G.ext.same]
  exact hz

def physicalPatch (G : Net b p y l q) (i : Fin b.free) (x : b.Space) : Patch :=
  offset G.frame (G.root i) + G.diff true (x-y) (G.root i)

variable {r : Run} {j : ℕ} {B : Book} {γ : ℝ} {Q : Measure b.Space}

theorem align_wall (val : r.a.Valid) (sp : r.Spaced j) (int : Interior r.a)
    (enc : Encoding r j B) (lo : 0 < γ) (hi : γ < 1)
    (piece : b.lift ∈ B.piece r γ j p b) (onP : OnPiece B r γ j p b Q)
    (G : Net b p (∫ x, x ∂Q) (r.spacing j) r.a.analytic)
    (hq : r.a.analytic ≤ 1/2000) (card : (b.placed p (∫ x, x ∂Q)).card = b.fixed+b.free)
    {i : Fin b.free} (hd : deep r j p b (∫ x, x ∂Q) i k)
    (ok : G.chartAt (G.root i) (8*2^k)) :
    ∃ a, ∀ x : b.Space, ∃ z, ∀ v ∈ ball (4*2^k),
      Code.moved p b x (testSource r p b i k v) = G.physicalPatch i x (turn a false v) + z := by
  let y := ∫ x, x ∂Q
  obtain ⟨old,rel,fr,origin,source⟩ := source_frame val sp int enc lo hi piece onP hd
  obtain ⟨a,w,map⟩ := moved_period old rel int.2.1 fr.positive i source
    (G.wall_frame hq fr ok) origin (by rw [wallPatch,offset_zero,add_zero])
  refine ⟨a,fun x => ⟨p.wrap (y i)+p.shift w+G.lift (x-y) (G.root i).1,fun v hv => ?_⟩⟩
  have room := in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hv))
  let t := turn a false v
  have hit : p.wrap (Code.moved p b y (testSource r p b i k v)) =
      p.wrap (G.ext.layout.lift (move G.frame t (G.root i)).1) := by
    rw [map _ room,wrap_add]
    exact G.wall_wrap i t
  rw [G.moved_lift old card (source.mem v room) hit x,map _ room]
  change p.wrap (y i) + offset G.frame (G.root i) t + p.shift w +
    G.lift (x-y) (move G.frame t (G.root i)).1 =
    offset G.frame (G.root i) t + G.diff true (x-y) (G.root i) t + _
  rw [G.diff_eq]
  simp only [show ∀ u e, G.components true u e = G.lift u e.1 from fun _ _ => rfl]
  abel

end Orient.Vib.Pinned.Net

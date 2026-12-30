import Order.RingLabels
import Order.SourceFrame

noncomputable section
open LJ Real Filter Finset MeasureTheory
open scoped Classical
namespace Orient.Rec
open Concrete Code Fibre Vib.Pinned

theorem ring_margin {r : Run} {j i k : ℕ} {B : Book} {b : Record} {p : Period} {c : Plane}
    {γ : ℝ} {Q : Measure b.Space} {u : Fin b.free} {P : Patch}
    (val : r.a.Valid) (sp : r.Spaced j) (int : Interior r.a)
    (enc : Encoding r j B) (lo : 0 < γ) (hi : γ < 1)
    (piece : b.lift ∈ B.piece r γ j p b) (onP : OnPiece B r γ j p b Q)
    (hd : deep r j p b (∫ x, x ∂Q) u k)
    (mem : u ∈ ringSites r j p b i c) (hk : k ≤ r.a.topBit i)
    (center : p.wrap (P 0) = p.wrap (b.lift u))
    (frame : Frame (support p (b.placed p b.lift)) (r.spacing (birth r.a k)) (2^k) P)
    (x : b.Space) (pass : x ∉ wallHit r j p b i c) :
    ∀ z ∈ lengths (moved p b x ∘ P) 0 k,
      √(2^k)*z/r.a.b ≤ 1-2/(r.a.R i:ℝ) := by
  let S := support p (b.placed p b.lift)
  let Y := testSource r p b u k
  obtain ⟨_, _, frozen, origin, source⟩ := source_frame val sp int enc lo hi piece onP hd
  obtain ⟨w, hw⟩ := (p.wrap_spec (P 0)).2
  let T (z : Plane) := z - p.shift w
  have maps : Set.MapsTo T S S := fun _ hz => shifted_support hz w
  have root : T (P 0) = Y 0 :=
    (sub_eq_iff_eq_add.mpr hw).trans (center.trans origin.symm)
  obtain ⟨a, align⟩ := frame_transport frozen.positive (by norm_num : (0:ℝ) ≤ 1/1000)
    maps (by intros; simp [T]) frame source root
  have shift (z : Plane) : moved p b x (z+p.shift w) = moved p b x z + p.shift w := by
    simp only [Code.moved, Vib.wrap_add]
    split
    · exact add_right_comm _ _ _
    rfl
  have match_patch (v) (hv : v ∈ ball (4*2^k)) :
      (moved p b x ∘ P) v = (moved p b x ∘ Y) (turn a false v) + p.shift w := by
    have e : P v = Y (turn a false v) + p.shift w :=
      sub_eq_iff_eq_add.mp (align v (in_ball.mpr (Nat.le_succ_of_le (in_ball.mp hv))))
    rw [Function.comp_apply, e, shift, Function.comp_apply]
  have perm := tests_perm (s := 2^k) (X := moved p b x ∘ P) (Y := moved p b x ∘ Y)
    (z := p.shift w) (one_le_pow₀ (by decide)) a match_patch
  have lengths_perm : (lengths (moved p b x ∘ P) 0 k).Perm
      ((tests (2^k)).map fun f => frob (f (moved p b x ∘ Y))) := by
    simpa only [lengths, zero_add, List.map_map, Function.comp_def] using perm.map frob
  intro z hz
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (lengths_perm.mem_iff.mp hz)
  obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hf
  let d : TestIndex b (r.a.topBit j) := (u, ⟨⟨k, Nat.lt_succ_of_le hd.1⟩, t⟩)
  have hit : d ∈ ringIndices r j p b i c := mem_filter.mpr ⟨mem_univ _, mem, hk⟩
  exact le_of_not_gt fun bad => pass ⟨d, hit, bad⟩

end Orient.Rec

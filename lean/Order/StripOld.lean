import Order.MiddleLoad
import Order.StripRadius
import Orient.Swap.Loc.Physical
import Orient.Swap.Str.Tests

noncomputable section
open LJ LJ.Local Set Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def varying (a : Params) (j n : ℕ) (both : Bool) (i : Index a j) :=
  let t := (indices a j).get i
  let f := coord (a.R j) (n+1) both
  ∃ u, hex u ≤ 4*2^t.level ∧ f (t.root+u) ≠ f t.root

theorem source_margin {a : Params} {j n : ℕ} {l : ℝ} {p : Period} {ν : Channel}
    {both : Bool} {x X : Patch} (hb : 0 < a.b) (ht : 0 < a.β)
    (hw : 0 < width (a.R j) (n+1)) (small : 8*a.scale j ≤ width (a.R j) (n+1))
    (old : regularity a j X (motion (a.R j) l p ν) ≠ 0)
    (eq : ∀ v ∈ region (a.R j) (n+1), x v = field a j l p ν X v)
    (i : Index a j) (h : varying a j n both i) :
    ‖argument a j i x‖ ≤ 1-1/(a.R j:ℝ) := by
  let t := (indices a j).get i
  have root : midRoot (a.R j) t.root := ⟨(index_spec i).1,(index_spec i).2.1⟩
  have level : t.level ≤ a.topBit j := (index_spec i).2.2.1
  have test : t.fn ∈ tests (2^t.level) := (index_spec i).2.2.2
  have narrow : 8*2^t.level ≤ width (a.R j) (n+1) :=
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide : 0 < 2) level)).trans small
  obtain ⟨u,hu,diff⟩ := h
  obtain ⟨lo,hi,inside⟩ := change_location (v := t.root) (u := u) (both := both)
    hw narrow hu diff
  have room : 16*2^t.level ≤ a.R j := by
    have d := depth_small (a.R j) (n+1)
    rw [depth_succ] at d
    omega
  have mem : ‖argument a j i x‖ ∈ scaled a (annField (a.R j) x) t.root t.level := by
    change ‖t.eval a j x‖ ∈ scaled a (common (a.R j) x) t.root t.level
    rw [Test.eval,norm_smul,Real.norm_of_nonneg (by positivity),pack_norm,div_mul_eq_mul_div]
    exact List.mem_map_of_mem (List.mem_map_of_mem test)
  have same : scaled a x t.root t.level = scaled a (field a j l p ν X) t.root t.level :=
    scaled_congr a fun y hy => eq _ (inside y hy)
  rw [mid_mask root room,same,scaled_physical (j := j) l p ν] at mem
  obtain ⟨d,hd,value⟩ := List.mem_map.mp mem
  obtain ⟨f,hf,fd⟩ := List.mem_map.mp hd
  have original : d ∈ lengths X t.root t.level := by
    refine List.mem_map.mpr ⟨f,hf,?_⟩
    refine (congrArg frob (test_local (F := fun y => X (t.root+y))
      (G := fun y => physical a j l p ν (field a j l p ν X) (t.root+y)) ?_ hf)).trans fd
    intro y hy
    exact (field_eq ht X (annulus_mem.mpr (mid_inside root room hy))).symm
  have hr : 0 < (a.R j:ℝ) := Nat.cast_pos.mpr (by have := root.2; omega)
  have gap := margin_old hr old lo (by omega) level original
  rw [← value]
  linarith only [gap]

end Orient.Swap.Str

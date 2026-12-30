import Order.MiddleBits
import Order.RateCloud

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

theorem agree_annulus {S : Finset Lattice} {Y Z : Patch} {p : Period} {z : Plane} {b : ℝ}
    (hy : ∀ v ∈ S, Close p z b (p.wrap (Y v)) → Y v = Z v)
    (hz : ∀ v ∈ S, Close p z b (p.wrap (Z v)) → Y v = Z v) :
    Agree p z b (End.down p (End.sites Y S)) (End.down p (End.sites Z S)) := by
  intro x hx
  simp only [End.down_rep, End.sites, image_image, End.rep, mem_image, Function.comp_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, by rw [hy v hv hx]⟩
  rintro ⟨v, hv, rfl⟩
  exact ⟨v, hv, by rw [hz v hv hx]⟩

theorem bit_agreement {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    {e f : Seam} {v : Lattice} (c : End.Context a U j p q ν)
    (br : End.bitRange a j)
    (same : seamField (run a U) j p ν e v = seamField (run a U) j p ν f v)
    (eq : ∀ g ∈ ({e,f} : Finset Seam), ∀ w ∈ Ring (a.R j),
      ‖seamField (run a U) j p ν g w - seamField (run a U) j p ν g v‖ ≤ End.width a j →
        seamField (run a U) j p ν e w = seamField (run a U) j p ν f w) :
    rootBit (run a U) j p ν e v = rootBit (run a U) j p ν f v := by
  let Y := seamField (run a U) j p ν
  let cloud (g : Seam) : Set Plane := ↑((End.sites (Y g) (Ring (a.R j))).image Prod.fst)
  have view : End.nearView (cloud e) (cloud f) (Y e v) (Y f v) (End.width a j/4) := by
    intro z hz
    have le : ‖z‖ ≤ End.width a j := by linarith only [hz, norm_nonneg z]
    have match_site (g) (hg : g ∈ ({e,f} : Finset Seam)) (w) (hw : w ∈ Ring (a.R j))
        (hit : Y g w = z + Y g v) : Y e w = Y f w := by
      apply eq g hg w hw
      change ‖Y g w-Y g v‖ ≤ _
      rwa [hit, add_sub_cancel_right]
    change Y e v = Y f v at same
    simp only [cloud, End.sites, image_image, mem_coe, mem_image, Function.comp_apply]
    constructor
    · rintro ⟨w, hw, hit⟩
      exact ⟨w, hw, by rw [← match_site e (by simp) w hw hit, ← same, hit]⟩
    rintro ⟨w, hw, hit⟩
    exact ⟨w, hw, by rw [match_site f (by simp) w hw hit, same, hit]⟩
  refine sum_congr rfl fun k hk => congrArg Real.log ?_
  have level : k ≤ a.topBit j := Nat.le_of_lt_succ (mem_range.mp hk)
  obtain ⟨pos, bound⟩ := c.bit_reach br level
  exact End.bit_local pos c.test.τ.1 br.1 (S := cloud e) (T := cloud f)
    (x := Y e v) (y := Y f v) (fun z hz => view z (hz.trans bound)) ∅

end Orient.Swap.Str

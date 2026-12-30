import Order.MiddleBits
import Order.RateCloud

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def endLabel (R : ℕ) (v w : Lattice) : Prop :=
  if 2*rad v < 3*R then rad w < 2*R else 9*R ≤ 2*rad w

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    {e f : Seam} {v w : Lattice}

theorem ring_cloud (c : End.Context a U j p q ν)
    (he : e ∈ (run a U).seams j p ν) :
    let r := run a U
    End.RateCloud (End.length r j) (centre (a.R j) p ν)
      (End.sites (seamField r j p ν e) (Ring (a.R j))) p := by
  intro r
  refine ⟨c.lp,?_,?_⟩
  · refine le_trans ?_ c.hp
    change 100*((run a U).spacing j*a.R j) ≤ a.Lstar*a.R j
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [c.scale.2.2.2.1,c.upper,c.pos])
      (Nat.cast_nonneg _)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨lo,hi⟩ := annulus_mem.mp hi
  exact c.near_centre he (in_supplied lo hi) hi.le

theorem end_near (c : End.Context a U j p q ν)
    (he : e ∈ (run a U).seams j p ν) (hf : f ∈ (run a U).seams j p ν)
    (hv : v ∈ Ring (a.R j) \ midSet (a.R j)) (hw : w ∈ Ring (a.R j))
    (near : sepDist p (seamField (run a U) j p ν e v) (seamField (run a U) j p ν f w)
      ≤ End.width a j) :
    endLabel (a.R j) v w := by
  let x := seamField (run a U) j p ν e v
  let y := seamField (run a U) j p ν f w
  let z := centre (a.R j) p ν
  let L := End.length (run a U) j
  obtain ⟨mv,out⟩ := mem_sdiff.mp hv
  obtain ⟨vl,vh⟩ := annulus_mem.mp mv
  obtain ⟨wl,wh⟩ := annulus_mem.mp hw
  have sv : v ∈ supplied (a.R j) e.oldCore e.periodic := in_supplied vl vh
  have sw : w ∈ supplied (a.R j) f.oldCore f.periodic := in_supplied wl wh
  have room : 2*‖y-x‖ ≤ p.L := by
    have a₁ : ‖x-z‖ ≤ 9*L := c.near_centre he sv vh.le
    have a₂ : ‖y-z‖ ≤ 9*L := c.near_centre hf sw wh.le
    have tri := norm_sub_le_norm_sub_add_norm_sub y z x
    rw [norm_sub_rev z x] at tri
    linarith only [tri,a₁,a₂,show 100*L ≤ p.L from (ring_cloud c he).large,show 0 < L from c.lp]
  have close : ‖y-x‖ ≤ End.width a j := (Rec.short_sep room).symm.trans_le near
  have gap (u t : Plane) (ht : ‖u-t‖ ≤ End.width a j) :
      End.coord a j p ν u ≤ End.coord a j p ν t + L/20 := by
    refine (End.rho_le (angle (a.R j) p ν) z u t).trans (add_le_add le_rfl ?_)
    linarith only [ht,show End.width a j ≤ L/40 from c.bounds.2]
  have forward := gap y x close
  have back := gap x y ((norm_sub_rev x y).trans_le close)
  have px := abs_le.mp (c.position he sv)
  have py := abs_le.mp (c.position hf sw)
  have length_eq : L = (run a U).spacing j * a.R j := rfl
  have lp : 0 < L := c.lp
  have right : 8*rad w ≤ 8*rad v+a.R j := by
    suffices 8*(rad w:ℝ) ≤ 8*(rad v:ℝ)+a.R j by exact_mod_cast this
    apply le_of_mul_le_mul_left _ c.pos
    linarith only [forward,px.2,py.1,length_eq,lp]
  have left : 8*rad v ≤ 8*rad w+a.R j := by
    suffices 8*(rad v:ℝ) ≤ 8*(rad w:ℝ)+a.R j by exact_mod_cast this
    apply le_of_mul_le_mul_left _ c.pos
    linarith only [back,px.1,py.2,length_eq,lp]
  unfold endLabel
  split
  · omega
  next high =>
    have outer : 19*a.R j ≤ 4*rad v := by
      by_contra! inside
      exact out (mem_filter.mpr ⟨Evo.mem_box.mpr vh.le,le_of_not_gt high,inside⟩)
    omega

end Orient.Swap.Str

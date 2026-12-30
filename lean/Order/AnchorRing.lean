import Order.ShiftRing
import Order.TestMotion

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete Code

theorem anchor_distance {r : Run} {j i : ℕ} {p : Period} {X : Cloud}
    {γ : ℝ} {B : Book} {b : Record} {x : b.Space} {c : Plane} {P : Patch}
    {A : Finset Lattice} {θ l K : ℝ}
    (v : r.a.Valid) (hr : LargeR r.a) (hx : r.admissible j p X) (pin : c ∈ b.K)
    (d : Discrete r j B γ p X b) (rel : b.rel p r.a.ε b.lift x)
    (h : ringPatch r j p X i c P) (loc : anchor r.a i c P)
    (gap : 20*r.a.ε*r.a.R i ≤ discRadius r.a i/8)
    (small : K*r.a.lam*(r.a.R i:ℝ)^(1/8:ℝ) ≤ discRadius r.a i/4)
    (test : readings r.a i (residual p b P A θ l x) (K*r.a.lam)) :
    ‖fittedOrigin p b P A θ l x-c‖ ≤ discRadius r.a i/2 := by
  obtain ⟨u,hu,hn,du,dn,mid⟩ := loc
  have hc : c ∈ support p X := by
    rw [← Fibre.same_support d.placed,← Record.range_copies]
    rw [d.pins] at pin
    obtain ⟨k,_,rfl⟩ := mem_image.mp pin
    exact ⟨(.inl k,0),by simp [Record.copies,Record.pos,p.wrap_eq (d.domain k)]⟩
  let t := fittedOrigin p b P A θ l x
  let T := idealMotion t θ l
  have point (w : Lattice) (hw : w ∈ patch (r.a.R i) true) (dist : ‖P w-c‖ ≤ 20*r.a.R i) :
      ‖T w-P w‖ ≤ discRadius r.a i/4 + discRadius r.a i/8 := by
    have err : ‖moved p b x (P w)-T w‖ ≤ discRadius r.a i/4 :=
      (read_single test w (Swap.in_extended hw)).trans small
    have move := (Fibre.moves d v hx rel).2 _ (h w (patch_zone hr hw)).1 c hc
    rw [Fibre.moved_fixed d v hx pin x,sub_sub_sub_cancel_right] at move
    refine (norm_sub_le_norm_sub_add_norm_sub _ (moved p b x (P w)) _).trans
      (add_le_add ((norm_sub_rev ..).trans_le err) (move.trans ?_))
    linarith only [gap,mul_le_mul_of_nonneg_left dist v.2.2.2.2.2.2.2.2.1.le]
  have cancel : T u + T (-u) = (2:ℝ) • t := by
    unfold T idealMotion
    rw [add_add_add_comm,← map_add,← triPoint_add,add_neg_cancel,triPoint_zero,map_zero,
      add_zero,two_smul]
  have both := (norm_add_le (T u-P u) (T (-u)-P (-u))).trans
    (add_le_add (point u hu du) (point (-u) hn dn))
  rw [sub_add_sub_comm,cancel] at both
  have total := (norm_sub_le_norm_sub_add_norm_sub ((2:ℝ) • t) (P u+P (-u)) ((2:ℝ) • c)).trans
    (add_le_add both mid)
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num)] at total
  change ‖t-c‖ ≤ _
  linarith only [total]

end Orient.Rec

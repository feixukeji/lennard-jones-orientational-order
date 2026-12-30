import Order.RateShift

noncomputable section
open LJ LJ.Local Set Finset Real
open scoped Classical
namespace Orient.Swap.End
open Concrete

variable {a : Params} {i : ℕ} {l : ℕ → ℝ} {L : ℝ} {z w : Plane}
  {p q : Period} {C A : Cloud} {f g F G : Patch}

def matchBand (a : Params) (i : ℕ) (w : Plane) (p q : Period) (f g : Patch) :=
  ∀ v ∈ band a i,
    liftAt q (q.fold w) (g v) = liftAt p (p.fold w) (f v)+centreShift p q w

lemma matchBand.symm (b : matchBand a i w p q f g) : matchBand a i w q p g f := by
  intro v hv
  rw [b v hv,revert_shift p q,← sub_eq_add_neg,add_sub_cancel_right]

lemma shifted_factors (h : RateCloud L z (C ∪ A) p) (k : RateCloud L z (C ∪ A) q)
    (hw : ‖w-z‖ ≤ 10*L) (low : 0 < l i)
    (d : reach a i ≤ L) (near : ∀ v ∈ extend (patch (a.R i) true),
      ‖F v-p.fold w‖ ≤ reach a i-2*l i)
    (same : ∀ v ∈ extend (patch (a.R i) true), G v = F v+centreShift p q w) :
    let S := fun b => support b (down b C ∪ down b A)
    let V := patch (a.R i) true
    (∏ v ∈ V, Concrete.star (S q) (l i) (a.τ/2) a.τ 1.3 (G v) (fun j => G (v+eu j))) =
      ∏ v ∈ V, Concrete.star (S p) (l i) (a.τ/2) a.τ 1.3 (F v) (fun j => F (v+eu j)) := by
  intro S V
  symm
  refine prod_congr rfl fun v hv => shifted_star low (by norm_num) ?_ ?_
  · intro t ht
    have b : ‖t+F v-p.fold w‖ ≤ L := by
      rw [add_sub_assoc]
      exact (norm_add_le _ _).trans (by linarith only [ht,near v (in_extended hv),d])
    unfold S
    rw [same _ (in_extended hv),← add_assoc,← down_union,← down_union]
    exact support_recenter h k hw b
  intro j
  rw [same _ (spoke_mem hv j),same _ (in_extended hv),add_sub_add_right_eq_sub]

lemma rate_term (h : RateCloud L z (C ∪ A) p) (k : RateCloud L z (C ∪ A) q)
    (hw : ‖w-z‖ ≤ 10*L) (ts : TestScale a) (hr : Rec.LargeR a)
    (mp : ∀ k ∈ Finset.Icc 1 (12*Nat.clog 2 (a.R i)), 0 < mesh a (a.R i) k)
    (hl : l i ∈ Ioc (0:ℝ) (K₀ a)) (d : reach a i ≤ L)
    (lab : matchBand a i w p q f g)
    (same : ∀ v ∈ extend (patch (a.R i) true), G v = F v+centreShift p q w)
    (nz : centreTerm a l i p (down p C) (down p A) f (p.fold w) (p.fold w) F ≠ 0) :
    centreTerm a l i q (down q C) (down q A) g (q.fold w) (q.fold w) G =
      centreTerm a l i p (down p C) (down p A) f (p.fold w) (p.fold w) F := by
  let ν : Channel := (p.fold w,down p C,f)
  let μ : Channel := (q.fold w,down q C,g)
  let D := centreShift p q w
  let R := a.R i
  have big := Rec.radius_large hr i
  have one : 1 ≤ (a.R i:ℝ) := by exact_mod_cast (show 1 ≤ a.R i by omega)
  have close := (term_range ts one hl nz).2
  obtain ⟨ctr,mat,ang,move⟩ := shift_fit (ν := ν) (μ := μ) (p := p) (q := q)
    (z := D) big lab
  have offset : ‖q.fold w-centre R q μ‖ = ‖p.fold w-centre R p ν‖ := by
    rw [ctr,fold_shift p q,add_sub_add_right_eq_sub]
  have small : 2*l i ≤ L := by
    have b := (reach_ge one hl).2
    unfold reach at d
    linarith only [hl.1,b,d]
  have product := clients_recenter (i := i) (t := centre R p ν) h k hw hl.1 small ts
  have stars := shifted_factors h k hw hl.1 d close same
  have reg := shift_regular hr mp same (move (l i))
  unfold centreTerm
  dsimp only
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ stars) (congrArg₂ (· * ·) reg ?_)
  · refine prod_congr rfl fun v m => ?_
    rw [same _ (in_extended (mem_filter.mp m).1),fold_shift p q,add_sub_add_right_eq_sub]
  change cap _ (frob (matrix R q μ - (rotP (angle R q μ) _,rotP (angle R q μ) _))) *
      cap _ ‖q.fold w-centre R q μ‖ * (1-_) =
    cap _ (frob (matrix R p ν - (rotP (angle R p ν) _,rotP (angle R p ν) _))) *
      cap _ ‖p.fold w-centre R p ν‖ * (1-_)
  rw [mat,ang,offset]
  refine congrArg (_ * ·) (congrArg ((1:ℝ)-·) ?_)
  simp only [μ,ν,D] at ctr product
  rw [ctr,← down_union,← down_union]
  exact product

end Orient.Swap.End

import Orient.Rec.Active
import Orient.Rec.Fibre.Factor
import Orient.Rec.Fibre.Drift
import Orient.Evo.Low.Trigger

noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete Code

private lemma good_of_earlier_star {l d q t : ℝ} {S : Set Plane} {x : Plane} {f : Fin 6 → Plane}
    (hl : 0 < l) (hq : 0 < q) (inc : q < t) (small : t ≤ 1/1000)
    (drift : |d/l-1| ≤ (t-q)/100) (hx : x ∈ S) (inj : Function.Injective f)
    (mem : ∀ k, f k ∈ S ∧ f k ≠ x)
    (nz : Concrete.star S d q ((q+t)/2) 1.31 x f ≠ 0) : Good l t S x := by
  rw [div_sub_one hl.ne', abs_div, abs_of_pos hl, div_le_iff₀ hl] at drift
  have close : |d-l| ≤ 0.001*l :=
    drift.trans (mul_le_mul_of_nonneg_right (by linarith only [hq, small]) hl.le)
  obtain ⟨lo, hi⟩ := abs_le.mp close
  have hd : 0 < d := by linarith only [lo, hl]
  have sq : |d^2-l^2| ≤ (t-q)/4*l^2 := by
    rw [sq_sub_sq, abs_mul, abs_of_pos (add_pos hd hl), mul_comm (d+l)]
    refine (mul_le_mul drift (show d+l ≤ 3*l by linarith only [hi, hl])
      (add_pos hd hl).le ((abs_nonneg _).trans drift)).trans ?_
    linarith only [mul_nonneg (sub_nonneg.mpr inc.le) (sq_nonneg l)]
  have transfer {v : Plane} (h : err d v ≤ (q+t)/2) : err l v ≤ t := by
    have gap : (q+t)/2*(d^2-l^2) ≤ (t-q)/4*l^2 :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith only [hq, inc])).trans
        ((mul_le_of_le_one_left (abs_nonneg _) (by linarith only [inc, small])).trans sq)
    unfold err
    rw [← div_self (pow_pos hl 2).ne', ← sub_div, abs_div, abs_of_pos (pow_pos hl 2),
      div_le_iff₀ (pow_pos hl 2)]
    refine (abs_sub_le _ (d^2) _).trans ?_
    linarith only [Fibre.err_sq hd h, gap, sq]
  unfold Concrete.star at nz
  obtain ⟨tests, extra⟩ := mul_ne_zero_iff.mp nz
  have edge (k : Fin 6) : err l (f k-x) ≤ t ∧ err l (f (k+1)-f k) ≤ t ∧
      0 < Local.cross (f k-x) (f (k+1)-x) := by
    have mid : q < (q+t)/2 := by linarith only [inc]
    obtain ⟨lengths, turn⟩ := mul_ne_zero_iff.mp (prod_ne_zero_iff.mp tests k (mem_univ k))
    obtain ⟨a, b⟩ := mul_ne_zero_iff.mp lengths
    exact ⟨transfer (Fibre.fall_ne mid a).le, transfer (Fibre.fall_ne mid b).le,
      (div_pos_iff_of_pos_right (pow_pos hd 2)).mp
        (lt_trans (by norm_num) (Fibre.rise_ne (by norm_num) turn))⟩
  refine ⟨hx, f, inj, fun k => ⟨(mem k).1, (mem k).2, ?_⟩, ?_, edge⟩
  · have len := (abs_le.mp (Fibre.err_len hl (edge k).1)).2
    linarith only [len, mul_le_mul_of_nonneg_right small hl.le, hl]
  intro z hz near
  by_contra miss
  have off : rise 1.31 1.34 (‖z-x‖/d) = 0 := by
    by_contra live
    have far := (lt_div_iff₀ hd).mp (Fibre.rise_ne (by norm_num) live)
    linarith only [far, near.2, lo, hl]
  exact extra (Fibre.vanishes ⟨z,hz⟩ (by
    rw [ite_eq_right (show ¬(z = x ∨ z ∈ Set.range f) from not_or.mpr ⟨near.1, miss⟩)]
    exact off))

theorem trigger_one {r : Run} {j i : ℕ} {p : Period} {X : Cloud} {x : Plane}
    (sp : r.Spaced j) (hx : r.admissible j p X)
    (ht : 0 < r.a.τ) (hs : r.a.τ ≤ 1/1000) (hc : r.a.c ≤ 1/100)
    (hb : 1 < r.a.B) (hij : i < j) (m : x ∈ active r j p X i) :
    let Y := keepBits (r.a.topBit i) X
    ∃ y ∈ Y, y.1 = x ∧ trigger r.a (r.spacing i) i (support p Y) y = 1 := by
  intro Y
  let keep (z : Plane × Bits) := (z.1, z.2.filter (· ≤ r.a.topBit i))
  have kept (z) (hz : z ∈ X) : keep z ∈ Y := mem_image_of_mem keep hz
  rcases mem_union.mp m with bad | selected
  case inr =>
    obtain ⟨a, ha, rfl⟩ := mem_image.mp selected
    obtain ⟨ha, low⟩ := mem_filter.mp ha
    have top : r.a.topBit i ≤ r.a.topBit j := monotone_nat_of_le_succ (top_mono hb) hij.le
    obtain ⟨z, hz, pos, bit⟩ := ((selections_ok (γ := 1) hx).2.1 a ha).2 (low.trans top)
    refine ⟨keep z, kept z hz, pos, ?_⟩
    unfold trigger
    exact ite_eq_left ⟨a.2, mem_filter.mpr ⟨bit, low⟩, low⟩
  obtain ⟨z, hz, rfl⟩ := mem_image.mp bad
  obtain ⟨hz, fail⟩ := mem_filter.mp hz
  refine ⟨keep z, kept z hz, rfl, ?_⟩
  have same : points Y = points X := by
    apply Subtype.ext
    simp [Y, keepBits, points, Finset.coe_image, Set.image_image]
  have root : z.1 ∈ support p X :=
    Set.mem_iUnion₂.mpr ⟨_, ⟨⟨z, hz, rfl⟩, (hx.2.2.2.1 z hz).1⟩, 0, by simp⟩
  have inc := (Evo.Low.tolerance r.a ht i).2.1
  have mono : Monotone r.a.tol :=
    monotone_nat_of_le_succ fun k => (Evo.Low.tolerance r.a ht k).2.1.le
  have drift : |r.spacing i/r.spacing j-1| ≤ (r.a.tol (i+1)-r.a.tol i)/100 :=
    (sp.2 i hij).1.trans ((mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr inc.le)).trans_eq
      (by ring))
  have small : r.a.tol (i+1) ≤ 1/1000 := by
    linarith only [hs, (Evo.Low.tolerance r.a ht (i+1)).2.2]
  rw [show support p Y = support p X by rw [support, same]; rfl, trigger]
  split
  · rfl
  refine sub_eq_self.mpr (div_eq_zero_iff.mpr (Or.inl ((tsum_congr ?_).trans tsum_zero)))
  intro f
  by_contra nz
  exact fail ((good_of_earlier_star (spacing_pos hx) (Fibre.tol_bounds ht i).1 inc small
    drift root f.property.1 f.property.2 nz).mono (mono hij))

end Orient.Rec

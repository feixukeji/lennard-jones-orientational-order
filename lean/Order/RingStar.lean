import Order.OldStar
import Order.DeepRing
import Orient.Rec.Fibre.Shared
import Orient.Rec.Fibre.MeanPatch

noncomputable section
open LJ LJ.Local Real Finset
open scoped Classical
namespace Orient.Rec
open Concrete Code Fibre

lemma ring_pin_distance {r : Run} {j : ℕ} {p : Period} {X : Cloud} {γ : ℝ}
    {B : Book} {b : Record} {x : b.Space} {c u : Plane}
    (R : Ready r j) (hx : r.admissible j p X) (d : Discrete r j B γ p X b)
    (rel : b.rel p r.a.ε b.lift x) (pin : c ∈ b.K) (hu : u ∈ support p X) :
    (1-r.a.ε)*sepDist p c u ≤ sepDist p c (moved p b x u) ∧
      sepDist p c (moved p b x u) ≤ (1+r.a.ε)*sepDist p c u := by
  have card : (b.placed p b.lift).card = b.fixed+b.free := by
    rw [d.placed, d.card]
    exact card_image_of_injOn fun _ ha _ hb e =>
      fst_inj R.valid.2.2.1 hx.2.2.2.2 ha hb (Prod.mk.inj e).1
  rw [d.pins] at pin
  obtain ⟨m, _, hm⟩ := mem_image.mp pin
  rw [p.wrap_eq (d.domain m)] at hm
  subst c
  rw [← same_support d.placed, ← Record.range_copies] at hu
  obtain ⟨a, rfl⟩ := hu
  rw [moved_copy card, p.sep_symm (b.pin m) (b.copies p b.lift a),
    p.sep_symm (b.pin m) (b.copies p x a), Record.sep_copies, Record.sep_copies]
  exact ⟨Record.rel_lower rel (by linarith only [R.int.2.1]) a.1 (.inl m),
    Record.rel_upper rel R.valid.2.2.2.2.2.2.2.2.1.le a.1 (.inl m)⟩

theorem ring_star {r : Run} {j i : ℕ} {p : Period} {X Y : Cloud}
    {N : ℕ → Finset Plane} {c : Plane} {γ : ℝ} {B : Book}
    {b : Record} {x : b.Space} {u : Plane} {f : Fin 6 → Plane}
    (R : Ready r j) (hr : LargeR r.a)
    (hx : r.admissible j p X) (hy : r.admissible j p Y)
    (net : Hierarchy p (step r j) (active r j p X) N)
    (hc : c ∈ clean r j p X N i) (hij : i < j)
    (enc : Encoding r j B) (eq : B.encode = encode r) (lo : 0 < γ) (hi : γ < 1)
    (src : B.encode γ j p X = b) (dst : B.encode γ j p Y = {b with lift := x})
    (hu : u ∈ support p X) (hf : ∀ k, f k ∈ support p X)
    (low : 16*step r j i ≤ sepDist p c u) (high : sepDist p c u ≤ 50000*step r j i)
    (cyc : Cyclic (r.spacing j) (r.a.tol j) (support p X) u f) :
    let T := moved p b x
    Concrete.star (support p (keepBits (r.a.topBit i) Y)) (r.spacing i)
      (r.a.τ/2) r.a.τ 1.3 (T u) (T ∘ f) = 1 := by
  intro T
  have data (Z : Cloud) (hZ : r.admissible j p Z) :
      let d := B.encode γ j p Z
      Discrete r j B γ p Z d ∧ ∀ z ∈ B.piece r γ j p d, d.rel p r.a.ε d.lift z := by
    obtain ⟨sel, _, _, pins, dom, card, pl, _, rel, _⟩ := (enc γ lo hi p).2 Z hZ
    exact ⟨⟨sel, pins, dom, card, pl⟩, rel⟩
  have left := data X hx
  have right := (data Y hy).1
  rw [src] at left
  rw [dst] at right
  have rel := left.2 x ⟨Y, hy, dst⟩
  have placed : b.placed p x = Y.image (fun z => (z.1,∅)) := right.placed
  obtain ⟨maps, control⟩ := moves left.1 R.valid hx rel
  rw [same_support placed] at maps
  rw [eq] at src dst
  have pins : fixed r j p X = b.K := congrArg Record.K src
  have same := (equal_active (γ := γ) hx hy
    ((congrArg Record.word src).trans (congrArg Record.word dst.symm))
    (pins.trans (congrArg Record.K dst.symm))).2.2
  have centre := (mem_filter.mp hc).1
  have fixed_c : c ∈ fixed r j p X := by
    have act := (net.net i).sub (mem_filter.mp centre).1
    rcases mem_union.mp act with bad | sel
    · exact failures_subset hx bad
    obtain ⟨a, ha, rfl⟩ := mem_image.mp sel
    exact selected_fixed (mem_filter.mp ha).1
  obtain ⟨lower, upper⟩ := ring_pin_distance R hx left.1 rel (pins ▸ fixed_c) hu
  have drift := mul_le_mul_of_nonneg_right R.int.2.1 (p.sep_nonneg c u)
  have room : 8*step r j i ≤ sepDist p c (T u) ∧ sepDist p c (T u) ≤ 100000*step r j i := by
    unfold T
    constructor <;> linarith only [lower, upper, drift, low, high, net.pos i]
  have good (z : Plane) (hz : z ∈ support p Y) (dist : sepDist p z (T u) ≤ 2*step r j i) :
      Good (r.spacing j) (r.a.tol j) (support p Y) z := by
    obtain ⟨a, ha, wrap⟩ := support_wrap hz
    apply unwrapped_good hz
    rw [← wrap]
    by_contra bad
    have act : a.1 ∈ active r j p Y i :=
      mem_union_left _ (mem_image_of_mem Prod.fst (mem_filter.mpr ⟨ha, bad⟩))
    rw [← same] at act
    apply net.no_active centre act
    have sep : sepDist p c a.1 = sepDist p c z := by
      rw [wrap, ← p.sep_wrap c z, p.wrap_eq (fixed_domain hx fixed_c)]
    have back := p.sep_triangle c (T u) z
    rw [p.sep_symm (T u) z] at back
    exact ⟨by linarith only [sep, room.1, dist, p.sep_triangle c z (T u), net.pos i],
      by linarith only [sep, room.2, dist, back, net.pos i]⟩
  have hl := spacing_pos hx
  have ht := R.valid.2.2.2.2.2.2.1
  have tol := Fibre.tol_bounds ht j
  have small : r.a.tol j ≤ 1/1000 := by linarith only [tol.2, R.int.2.2.1]
  have base := good (T u) (maps hu) (by rw [p.sep_self]; exact mul_nonneg (by norm_num) (net.pos i).le)
  have spokes := spokes_of_err (x := u) (f := f) hl tol.1.le (by linarith only [small]) cyc.2
  have moved_spokes := transport_spokes (T := T) hl R.int.2.1 spokes fun k =>
    control _ (hf k) _ hu
  have cycle := cyclic_of_short hl base small moved_spokes (fun k => maps (hf k))
  have keep : points (keepBits (r.a.topBit i) Y) = points Y := by
    apply Subtype.ext
    simp [keepBits, points, Finset.coe_image, Set.image_image]
  rw [show support p (keepBits (r.a.topBit i) Y) = support p Y by rw [support, keep]; rfl]
  refine old_star ht R.int.2.2.1 R.int.2.2.2.1 hl R.spaced hij base ?_ cycle
  intro z hz near
  refine good z hz ((p.sep_le_norm _ _).trans (near.2.trans ?_))
  unfold step
  linarith only [mul_le_mul_of_nonneg_right (hr i).1 hl.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) r.a.buffer) hl.le, hl]

end Orient.Rec

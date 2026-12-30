import Orient.Observable
import SunHu.Stars

open LJ LJ.Local
namespace Orient

namespace Cyclic
open Real Finset SunHu
open scoped Classical

variable {ℓ q : ℝ} {u v : Plane} {w : Fin 6 → Plane}

/- The positive counterclockwise arc, with a full turn for equal arguments. -/
private noncomputable def arc (u v : Plane) : ℝ :=
  ray v - ray u + if ray v ≤ ray u then 2 * π else 0

private lemma arc_bounds (u v : Plane) : 0 < arc u v ∧ arc u v ≤ 2 * π := by
  have hu : -π < ray u ∧ ray u ≤ π := ag_mem u
  have hv : -π < ray v ∧ ray v ≤ π := ag_mem v
  unfold arc
  split <;> constructor <;> linarith

private lemma dot_arc (u v : Plane) :
    inner ℝ v u = ‖v‖ * ‖u‖ * cos (arc u v) := by
  unfold arc
  split <;> simp only [cos_add_two_pi, add_zero] <;> exact inner_eq_cos v u

private lemma cross_arc (u v : Plane) :
    Local.cross u v = ‖u‖ * ‖v‖ * sin (arc u v) := by
  unfold arc
  split <;> simp only [sin_add_two_pi, add_zero] <;> exact cross_eq_sin u v

private lemma side (hl : 0 < ℓ) (hq : q ≤ 1 / 100) (hu : lengthOK ℓ q u) :
    0.99 * ℓ ^ 2 ≤ ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 ≤ 1.01 * ℓ ^ 2 := by
  have h := abs_le.mp (le_trans hu hq)
  rw [le_sub_iff_add_le, le_div_iff₀ (sq_pos_of_pos hl),
    sub_le_iff_le_add, div_le_iff₀ (sq_pos_of_pos hl)] at h
  constructor <;> linarith

private lemma triangle (hl : 0 < ℓ) (hq : q ≤ 1 / 100)
    (hu : lengthOK ℓ q u) (hv : lengthOK ℓ q v) (he : lengthOK ℓ q (v - u)) :
    0.46 < cos (arc u v) ∧ cos (arc u v) < 0.54 ∧
      (0 < Local.cross u v ↔ 0 < sin (arc u v)) := by
  have a := side hl hq hu
  have b := side hl hq hv
  have c := side hl hq he
  rw [norm_sub_sq_real, dot_arc] at c
  have low {z : Plane} (h : 0.99 * ℓ ^ 2 ≤ ‖z‖ ^ 2) : 0.99 * ℓ ≤ ‖z‖ :=
    le_of_sq_le_sq (by linarith [sq_nonneg ℓ]) (norm_nonneg _)
  have lo := mul_le_mul (low b.1) (low a.1) (by positivity) (norm_nonneg v)
  have hi : ‖v‖ * ‖u‖ ≤ 1.01 * ℓ ^ 2 := by linarith [sq_nonneg (‖v‖ - ‖u‖)]
  have hp : 0 < ‖v‖ * ‖u‖ := lt_of_lt_of_le (by positivity) lo
  refine ⟨(mul_lt_mul_iff_right₀ hp).mp ?_, (mul_lt_mul_iff_right₀ hp).mp ?_, ?_⟩
  · linarith [sq_pos_of_pos hl]
  · linarith [sq_pos_of_pos hl]
  · rw [cross_arc, mul_comm ‖u‖, mul_pos_iff_of_pos_left hp]

/- Every tested edge gives a lower bound, regardless of the direction of the turn. -/
private lemma turn (hl : 0 < ℓ) (hq : q ≤ 1 / 100)
    (hu : lengthOK ℓ q u) (hv : lengthOK ℓ q v) (he : lengthOK ℓ q (v - u)) :
    π / 4 < arc u v ∧ (0 < Local.cross u v → arc u v < π / 2) ∧
      (arc u v < π → 0 < Local.cross u v) := by
  obtain ⟨hlo, hhi, hs⟩ := triangle hl hq hu hv he
  obtain ⟨ha, hb⟩ := arc_bounds u v
  refine ⟨?_, ?_, fun h => hs.mpr (sin_pos_of_pos_of_lt_pi ha h)⟩
  · by_contra! h
    have hcos := cos_le_cos_of_nonneg_of_le_pi ha.le (by linarith [pi_pos]) h
    rw [cos_pi_div_four] at hcos
    have : (1.08 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  · intro h
    have hπ : arc u v < π := by
      by_contra! h'
      have hn := sin_nonpos_of_nonpos_of_neg_pi_le (x := arc u v - 2 * π)
        (by linarith) (by linarith)
      rw [sin_sub_two_pi] at hn
      exact (hs.mp h).not_ge hn
    by_contra! h'
    have hcos := cos_le_cos_of_nonneg_of_le_pi (by positivity) hπ.le h'
    rw [cos_pi_div_two] at hcos
    linarith

/- The raw argument differences telescope. Each crossing of the cut adds 2π. -/
private noncomputable def cuts (w : Fin 6 → Plane) : Finset (Fin 6) :=
  univ.filter fun i => ray (w (i + 1)) ≤ ray (w i)

private lemma arc_sum (w : Fin 6 → Plane) :
    ∑ i, arc (w i) (w (i + 1)) = (cuts w).card * (2 * π) := by
  have h : (∑ i : Fin 6, ray (w (i + 1))) = ∑ i, ray (w i) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 6)) (fun i => ray (w i))
  unfold arc cuts
  rw [sum_add_distrib, sum_sub_distrib, h, sub_self, zero_add, ← sum_filter,
    sum_const, nsmul_eq_mul]

private lemma rotate_sorted (h : ∀ i, arc (w i) (w (i + 1)) < π / 2) :
    ∃ k : Fin 6, StrictMono (fun i => ray (w (k + i))) := by
  have ht : (cuts w).card < 2 := by
    have hu : (cuts w).card * (2 * π) < 6 * (π / 2) := by
      rw [← arc_sum]
      simpa using sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h i)
    have : ((cuts w).card : ℝ) < 2 :=
      lt_of_mul_lt_mul_right (by linarith [pi_pos]) two_pi_pos.le
    exact_mod_cast this
  obtain ⟨m, hm, hmax⟩ := univ.exists_max_image (fun i => ray (w i)) univ_nonempty
  have hp : 0 < (cuts w).card :=
    card_pos.mpr ⟨m, mem_filter.mpr ⟨hm, hmax (m + 1) (mem_univ _)⟩⟩
  obtain ⟨j, hj⟩ := card_eq_one.mp (show (cuts w).card = 1 by omega)
  have inc (i : Fin 6) (hi : i ≠ j) : ray (w i) < ray (w (i + 1)) := by
    by_contra! hle
    have hi' : i ∈ cuts w := mem_filter.mpr ⟨mem_univ _, hle⟩
    rw [hj, mem_singleton] at hi'
    exact hi hi'
  refine ⟨j + 1, Fin.strictMono_iff_lt_succ.mpr fun i => ?_⟩
  have e : ∀ i : Fin 5, i.castSucc + 1 = i.succ := by decide
  have ne : ∀ j : Fin 6, ∀ i : Fin 5, j + 1 + i.castSucc ≠ j := by decide
  simpa only [add_assoc (j + 1), e] using inc _ (ne j i)

private lemma sorted_short (hm : StrictMono (fun i => ray (w i)))
    (lo : ∀ i, π / 4 < arc (w i) (w (i + 1))) (i : Fin 6) :
    arc (w i) (w (i + 1)) < π := by
  have hc : cuts w = {Fin.last 5} := by
    ext j
    simp only [cuts, mem_filter, mem_univ, true_and, mem_singleton, hm.le_iff_le]
    exact (show ∀ j : Fin 6, j + 1 ≤ j ↔ j = Fin.last 5 by decide) j
  let f (j) := arc (w j) (w (j + 1))
  have ht : ∑ j, f j = 2 * π := by
    dsimp only [f]
    rw [arc_sum, hc, card_singleton, Nat.cast_one, one_mul]
  have h5 : 5 * (π / 4) ≤ ∑ j ∈ univ.erase i, f j := by
    simpa [card_erase_of_mem] using
      (sum_le_sum (s := univ.erase i) (fun j _ => (lo j).le))
  change f i < π
  linarith [sum_erase_add univ f (mem_univ i), pi_pos]

private lemma successor {a : Fin 6 → ℝ} (ha : StrictMono a) {i j : Fin 6} (ne : i ≠ j) :
    (∀ k, ¬inArc (a i) (a j) (a k)) ↔ j = i + 1 := by
  simp only [inArc, ha.lt_iff_lt]
  revert ne
  revert i j
  decide

private lemma sorted_test (hm : StrictMono (fun i => ray (w i))) :
    regular ℓ q (univ.image w) ↔
      ∀ i, lengthOK ℓ q (w i) ∧ lengthOK ℓ q (w (i + 1) - w i) := by
  have hi : Function.Injective w := fun _ _ e => hm.injective (congrArg ray e)
  have step (i : Fin 6) :
      (∀ j, i = j ∨ (ray (w i) ≠ ray (w j) ∧
        ((∀ k, ¬inArc (ray (w i)) (ray (w j)) (ray (w k))) → lengthOK ℓ q (w j - w i)))) ↔
      lengthOK ℓ q (w (i + 1) - w i) := by
    constructor
    · intro h
      have ne : i ≠ i + 1 := (show ∀ i : Fin 6, i ≠ i + 1 by decide) i
      exact ((h _).resolve_left ne).2 ((successor hm ne).mpr rfl)
    · intro h j
      by_cases e : i = j
      · exact Or.inl e
      refine Or.inr ⟨hm.injective.ne e, fun h' => ?_⟩
      rw [(successor hm e).mp h']
      exact h
  simp only [regular, card_image_of_injective _ hi, card_univ, Fintype.card_fin,
    Nat.cast_ofNat, true_and, forall_mem_image, mem_univ, true_implies, hi.eq_iff, step]

private lemma regular_of_turns (hl : 0 < ℓ) (hq : q ≤ 1 / 100)
    (h : ∀ i, lengthOK ℓ q (w i) ∧ lengthOK ℓ q (w (i + 1) - w i) ∧
      0 < Local.cross (w i) (w (i + 1))) : regular ℓ q (univ.image w) := by
  obtain ⟨k, hm⟩ := rotate_sorted (w := w) fun i =>
    (turn hl hq (h i).1 (h (i + 1)).1 (h i).2.1).2.1 (h i).2.2
  have he : univ.image (fun i => w (k + i)) = univ.image w := by
    ext y
    simp only [mem_image, mem_univ, true_and]
    exact ((Equiv.addLeft k).surjective.exists (p := fun i => w i = y)).symm
  rw [← he, sorted_test hm]
  intro i
  rw [← add_assoc]
  exact ⟨(h _).1, (h _).2.1⟩

private lemma turns_of_regular {s : Finset Plane} (hl : 0 < ℓ) (hq : q ≤ 1 / 100)
    (h : regular ℓ q s) :
    ∃ w : Fin 6 → Plane, Function.Injective w ∧ univ.image w = s ∧
      ∀ i, lengthOK ℓ q (w i) ∧ lengthOK ℓ q (w (i + 1) - w i) ∧
        0 < Local.cross (w i) (w (i + 1)) := by
  have hs : s.card = 6 := by exact_mod_cast h.1
  have hi : Set.InjOn ray s := by
    intro u hu v hv e
    by_contra ne
    exact (((h.2 u hu).2 v hv).resolve_left ne).1 e
  let t := s.image ray
  have ht : t.card = 6 := (card_image_of_injOn hi).trans hs
  have hex (i : Fin 6) : ∃ u ∈ s, ray u = t.orderEmbOfFin ht i :=
    mem_image.mp (t.orderEmbOfFin_mem ht i)
  choose w hw he using hex
  have hm : StrictMono (fun i => ray (w i)) := by
    intro i j hij
    simp only [he]
    exact (t.orderEmbOfFin ht).strictMono hij
  have hw' : Function.Injective w := fun _ _ e => hm.injective (congrArg ray e)
  have eq : univ.image w = s := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i _ => hw i
    · rw [card_image_of_injective _ hw', card_univ, Fintype.card_fin, hs]
  refine ⟨w, hw', eq, ?_⟩
  rw [← eq, sorted_test hm] at h
  have ha (i) := turn hl hq (h i).1 (h (i + 1)).1 (h i).2
  exact fun i => ⟨(h i).1, (h i).2, (ha i).2.2 (sorted_short hm (fun j => (ha j).1) i)⟩

private lemma mem_ring (ℓ : ℝ) (S : Config) (x y : Plane) :
    y - x ∈ (ringWindow ℓ).points (S.shift (-x)) ↔ y ∈ S.val ∧ near ℓ x y := by
  rw [Window.mem_points]
  change y + -x ∈ (S.shift (-x)).val ∧ y - x ∈ (Metric.closedBall 0 (1.3 * ℓ) \ {0} : Set Plane) ↔ _
  rw [S.mem_shift, Set.mem_sdiff, mem_closedBall_zero_iff, Set.mem_singleton_iff, sub_eq_zero,
    show (1.3 : ℝ) = 13 / 10 by norm_num, near]
  exact and_congr_right fun _ => and_comm

lemma spokes_injective (hl : 0 < ℓ) (hq : q ≤ 1 / 100)
    (h : ∀ i, lengthOK ℓ q (w i) ∧ lengthOK ℓ q (w (i + 1) - w i) ∧
      0 < Local.cross (w i) (w (i + 1))) : Function.Injective w := by
  obtain ⟨k, hm⟩ := rotate_sorted (w := w) fun i =>
    (turn hl hq (h i).1 (h (i + 1)).1 (h i).2.1).2.1 (h i).2.2
  intro i j hij
  have a : i-k = j-k := hm.injective (by simpa only [add_sub_cancel] using congrArg ray hij)
  exact sub_left_inj.mp a

end Cyclic

open Cyclic SunHu Finset in
theorem cyclic_iff {ℓ q : ℝ} (hl : 0 < ℓ) (hq : q ≤ 1 / 100)
    (S : Config) (x : Plane) (hx : x ∈ S.val) :
    Good ℓ q S.val x ↔ SunHu.good ℓ q (S.shift (-x)) := by
  classical
  unfold good
  constructor
  · rintro ⟨_, v, _, hm, hex, h⟩
    let w (i) := v i - x
    have eq : (ringWindow ℓ).points (S.shift (-x)) = univ.image w := by
      ext z
      obtain ⟨y, rfl⟩ : ∃ y, y - x = z := ⟨z + x, add_sub_cancel_right _ _⟩
      rw [mem_ring]
      simp only [w, mem_image, mem_univ, true_and, sub_left_inj]
      exact ⟨fun hy => hex y hy.1 hy.2, by rintro ⟨i, rfl⟩; exact hm i⟩
    rw [eq]
    apply regular_of_turns hl hq
    intro i
    refine ⟨(h i).1, ?_, (h i).2.2⟩
    dsimp only [w]
    rw [sub_sub_sub_cancel_right]
    exact (h i).2.1
  · intro h
    obtain ⟨w, hi, eq, ht⟩ := turns_of_regular hl hq h
    have hm (y) : y ∈ S.val ∧ near ℓ x y ↔ ∃ i, w i = y - x := by
      rw [← mem_ring, ← eq]
      simp
    refine ⟨hx, fun i => w i + x, (add_left_injective x).comp hi, fun i => ?_, ?_, fun i => ?_⟩
    · exact (hm _).mpr ⟨i, (add_sub_cancel_right _ _).symm⟩
    · intro y hy hn
      obtain ⟨i, he⟩ := (hm y).mp ⟨hy, hn⟩
      exact ⟨i, eq_sub_iff_add_eq.mp he⟩
    · rw [add_sub_cancel_right, add_sub_add_right_eq_sub, add_sub_cancel_right]
      exact ht i

end Orient

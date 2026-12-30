import Order.VolumeSourceBudget

noncomputable section
open LJ Set Filter Topology MeasureTheory
open scoped Classical
namespace Orient.Evo.Volume
open Concrete Thin

namespace Source

variable {r : Run} {j k : ℕ} {D : Disc} {P Q t B sign : ℝ}
  {x : Args k} {σ : Fin k → Bits} {o : Op k}

private lemma estimate (pn : 1 ≤ P) (pay : budget r.a P Q ≤ r.a.C)
    (left : Data r j D.p t Q) (right : Data r j D.q t Q)
    (bn : 0 ≤ B) (ok : admissible r j D x σ o) (hs : |sign| = 1)
    (centre : ∀ u ∈ common r.a j D,
      sign * (Flow.atCentre r j D.p t x σ [o] (D.p.wrap u) -
        Flow.atCentre r j D.q t (D.e ∘ x) σ [o] (D.q.wrap (D.e u))) ≤
        P * (Flow.factor r.a)^6 * r.a.δ j * compareCharge r j D t B sign x σ o u) :
    sign * difference D (rateField r j t) x σ o ≤
      jump r j D P / (r.a.R j:ℝ)^2 * jumpGap r j D t B sign x σ o +
      slope r j * (1+B) * weight D (x o.1) := by
  have lx : x ∈ SectorSpace.domain r D.p k := Gas.near_sep D.left ok.1 ok.2.1
  have rx : D.e ∘ x ∈ SectorSpace.domain r D.q k :=
    Gas.near_sep D.right (Compare.right_ball ok) (Compare.right_sep ok)
  have size : 8*D.R ≤ D.q.L :=
    (mul_le_mul_of_nonneg_left D.nested (by norm_num : (0:ℝ) ≤ 8)).trans D.right
  have col := ok.2.2.1
  have lp := left.formula k x σ o lx col
  have rq := right.formula k (D.e ∘ x) σ o rx col
  let e := IsometryEquiv.refl Plane
  obtain ⟨ig, eg⟩ := split r.a j D.left e lp.2.1
  obtain ⟨ih, eh⟩ := split r.a j size D.e rq.2.1
  have inside_le := interior_bound (J := jumpGap r j D t B sign x σ o)
    (sign := sign) pn left.sc.dn left.sc.rn bn (ok.1 o.1) ig ih centre
  have off_p := left.exterior D.left e lx col o (ok.1 o.1) rfl bn hs
  have off_q := right.exterior size D.e rx col o (ok.1 o.1) rfl bn
    (show |-sign| = 1 by rw [abs_neg, hs])
  rw [difference, lp.2.2, rq.2.2, eg, eh]
  exact combine left.sc.rn left.sc.dn bn pay inside_le off_p off_q

end Source

theorem volume_of_centres (w : Window) (P : ℝ) (pn : 1 ≤ P) :
    ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U, a.Thin U →
      ∀ j, (run a U).Input j → centreSource (run a U) j P → volumeSource (run a U) j := by
  obtain ⟨Q, _, data⟩ := Source.periods w
  filter_upwards [data, Source.paid w P Q] with a h pay
  intro n v c U hu j hi centres D hp hq
  let r := run a U
  have left := h n v c U hu j hi D.p hp
  have right := h n v c U hu j hi D.q hq
  have dn := (left 0 (left_mem_Icc.mpr zero_le_one)).sc.dn
  refine ⟨Source.jump r j D P / (a.R j:ℝ)^2,
    div_nonneg (Source.jump_nn pn dn D) (sq_nonneg _), ?_⟩
  intro t ht B bn control k x σ o ok sign hs
  exact Source.estimate pn pay (left t ht) (right t ht) bn ok hs
    (centres D hp hq t ht B bn control k x σ o ok sign hs)

end Orient.Evo.Volume

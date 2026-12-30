import Orient.Rec.Atlas
import Orient.Rec.Charges
import Orient.Rec.Failures
import Orient.Rec.Overlap

/-! The discrete part of Lemma 4.2. The fixed particles are encoded as
an unordered set; the integer code determines their order and the number
of free coordinates. Relative displacement estimates are used only in
the last, pointwise part of the conclusion. -/
noncomputable section
open LJ Filter
namespace Orient.Rec
open Concrete Code

theorem records : Uniform D fun r B => ∀ j, r.Spaced j →
    ∀ γ p X, r.admissible j p X →
    let b := B.encode γ j p X
    let d := failed p (r.spacing j) (r.a.tol j) X
    Predictions r j p X ∧ Selections r j p X b ∧
    1 ≤ b.fixed ∧ b.fixed = b.K.card ∧
    b.K = Finset.univ.image (fun i => p.wrap (b.pin i)) ∧ (∀ i, b.pin i ∈ p.domain) ∧
    b.fixed+b.free = X.card ∧ b.placed p b.lift = X.image (fun x => (x.1,∅)) ∧
    (∀ Y, r.admissible j p Y →
      let b' := B.encode γ j p Y
      b.word <+: b'.word → b.word = b'.word ∧
        (∀ i ≤ Nat.clog 2 (r.a.M j), b.K.image (Record.cellIndex p (2^i)) =
          b'.K.image (Record.cellIndex p (2^i))) ∧
        (b.K = b'.K → b.withoutLift = b'.withoutLift)) ∧
    b.fixed ≤ r.a.geometryBound*b.W d ∧ b.W d ≤ r.a.geometryBound*b.Wplus d ∧
    1 ≤ b.Wplus d ∧
    ∀ y : b.Space, b.rel p r.a.ε b.lift y →
      separated p r.a.η (b.placed p y) ∧ (b.placed p y).card = X.card ∧
      (∀ i, ∀ x ∈ b.placed p y, sepDist p x.1 (y i) ≤ r.a.buffer * r.spacing j →
        Good (r.spacing j) r.a.analytic (support p (b.placed p y)) x.1) ∧
      (d:ℝ) ≤ r.a.geometryBound/2 *
        (deviation p (r.spacing j) r.a.analytic (b.placed p y) +
          failed p (r.spacing j) r.a.analytic (b.placed p y)) ∧
      b.depth p (r.spacing j) y ≤ r.a.geometryBound*(b.fixed+b.occupied p (r.a.M j)) := by
  intro w
  filter_upwards [predictions w,atlas_ok w,geom_eventually w,margins w,star_margin w,fail_budget w]
    with a fit atlas hg mar stars fail
  intro _ v _ U _ j sp γ p X hx
  let r := run a U
  let b := encode r γ j p X
  have hv : r.a.Valid := v
  have ax := atlas v r rfl j p
  obtain ⟨pos,count,pin,dom⟩ := encode_fixed (γ := γ) hx
  have sel := selections_ok (γ := γ) hx
  obtain ⟨c,pl⟩ := decode_cloud (γ := γ) hx v.2.2.1 (ax X hx)
  obtain ⟨k,h,t,dp⟩ := charges (γ := γ) hv sp hg hx
  refine ⟨fit v r rfl j p X hx,sel,pos,count,pin,dom,c,pl,
    fun Y hy => decode hx hy (ax X hx) (ax Y hy),k,h,t,?_⟩
  intro y hy
  have sm : r.a.η < r.spacing j/4 := mar.2.2 _ (sp.1 j le_rfl).1
  obtain ⟨sep,card,ap⟩ := mean_geometry hx sel pin c pl v.2.2.1 sm mar.1 (mar.2.1 j) hy
  exact ⟨sep,card,analytic_stars (b := b) hx rfl pin c v.2.2.1 pl stars hy,
    failure_charge (b := b) hx rfl pin pl v.2.2.1 mar.1 ((mar.2.1 j).trans (by norm_num)) fail hy,
    dp y ap⟩

end Orient.Rec

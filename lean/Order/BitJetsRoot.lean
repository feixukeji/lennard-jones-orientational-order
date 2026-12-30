import Order.BitJetsPatch

/-! Jets at a labelled site. The representative in the half-open period
may jump; the orbit identities hold for every choice of its lift. -/
noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

namespace BitJet
variable {a : Params} {U : Correction} {p : Period} {Y : Cloud}
  {j k e d : ℕ} {x : Plane} {l : ℝ}

lemma representative (p : Period) (C : Cloud) (u : Map) (hx : x ∈ p.domain) :
    ∃ b, p.wrap (mobile C u x) = shiftSite p C u x + p.shift b := by
  obtain ⟨b, eq⟩ := wrap_lift p (mobile C u x)
  refine ⟨-b, ?_⟩
  rw [shiftSite, liftMotion_apply hx, shift_neg, ← sub_eq_add_neg]
  exact eq_sub_iff_add_eq.mpr eq.symm

private lemma gate_shift (p : Period) (Y : Cloud) (x : Plane) (b : Lattice)
    (hl : 0 < l) (ht : 0 < a.τ) (small : a.τ ≤ 1/1000) (k : ℕ) :
    gateOn (support p Y) l a.τ (x+p.shift b) (2^k) = gateOn (support p Y) l a.τ x (2^k) := by
  apply End.shift_gate hl ht small (one_le_pow₀ (by decide))
  intro z _
  rw [← add_assoc]
  constructor
  · intro h
    simpa only [shift_neg, ← sub_eq_add_neg, add_sub_cancel_right] using support_shift h (-b)
  exact fun h => support_shift h b

-- Transport a nearby positive frame to any other nearby support. This
-- also controls the gate itself when the wall product is identically one.
private lemma gate_at_lift (h : Estimates a j p l k e d) (v : a.Valid)
    (sep : separated p a.η Y) (dom : ∀ y ∈ Y, y.1 ∈ p.domain)
    (hx : x ∈ support p Y) (C X : Cloud) :
    TwoCuts X (a.R j) e (fun u => gateOn (support p (Run.move p (mobile C u) Y))
      l a.τ (shiftSite p C u x) (2^k)) := by
  let S := fun u => support p (Run.move p (mobile C u) Y)
  let T := fun u => shiftSite p C u
  let B := support p Y
  have img (u) : S u = T u '' B := liftMotion_support dom _
  have pos := v.2.2.1
  have ht := v.2.2.2.2.2.2.1
  have near : ∀ᶠ u in 𝓝 (id : Map), InjOn (T u) B ∧
      separated p a.η (Run.move p (mobile C u) Y) ∧ ∀ y, ‖T u y-y‖ < a.η/4000 := by
    filter_upwards [(mobile_limit C).eventually (separation_near pos sep),
      shiftSite_near p C (show 0 < a.η/4000 by positivity)] with u m bound
    exact ⟨liftMotion_inj dom m.1, m.2, bound⟩
  by_cases on : ∃ᶠ u in 𝓝 (id : Map), 0 < gateOn (S u) l a.τ (T u x) (2^k)
  case neg =>
    refine (fixed_cuts X h.one e (left_mem_Icc.mpr zero_le_one)).congr ?_
    exact (not_frequently.mp on).mono fun _ off =>
      le_antisymm (le_min zero_le_one (le_max_left _ _)) (le_of_not_gt off)
  obtain ⟨u, active, inj, su, first⟩ := (on.and_eventually near).exists
  let P := chart (S u) l a.τ (T u x) (2^k)
  obtain ⟨m, ppos⟩ := Rec.Fibre.chart_of_gate h.spacing.1 ht h.small active
  have frame := Rec.Fibre.frame_of_factor h.spacing.1 ht h.small m ppos.ne'
  let V := Function.invFunOn (T u) B
  have undo (z) (hz : z ∈ S u) : V z ∈ B ∧ T u (V z) = z :=
    Function.invFunOn_pos (show z ∈ T u '' B by rwa [← img])
  let F : Patch := fun i => if i ∈ Concrete.ball (4*2^k+1) then V (P i) else 0
  have read (i) (hi : i ∈ Concrete.ball (4*2^k+1)) : F i = V (P i) := ite_eq_left hi
  have mem : F ∈ placements B x (2^k) := by
    have back (i) (hi : i ∈ Concrete.ball (4*2^k+1)) : T u (F i) = P i := by
      rw [read i hi]; exact (undo _ (m.2.2.1 hi)).2
    refine ⟨?_, ?_, fun i hi => (read i hi).symm ▸ (undo _ (m.2.2.1 hi)).1,
      fun _ hi => ite_eq_right hi⟩
    · rw [read _ (Rec.Fibre.zero_mem _), show P 0 = T u x from m.1]
      exact inj.leftInvOn_invFunOn hx
    intro i hi b hb eq
    exact m.2.1 hi hb ((back i hi).symm.trans ((congrArg (T u) eq).trans (back b hb)))
  refine (h.gate Y sep dom x F mem C X).congr ?_
  filter_upwards [near] with w hw
  let H := T w ∘ V
  have maps : MapsTo H (S u) (S w) := by
    rw [img w]
    exact fun y hy => ⟨V y, (undo y hy).1, rfl⟩
  have close (y) (hy : y ∈ S u) : ‖H y-y‖ ≤ a.η/2000 := by
    have r : ‖V y-y‖ < a.η/4000 := by
      have e := first (V y)
      rw [(undo y hy).2, norm_sub_rev] at e
      exact e
    exact (norm_sub_le_norm_sub_add_norm_sub _ (V y) _).trans
      (by change ‖T w (V y)-V y‖ + _ ≤ _; linarith only [r, hw.2.2 (V y)])
  have rel (y) (hy : y ∈ S u) (z) (hz : z ∈ S u) :
      ‖(H y-H z)-(y-z)‖ ≤ 1/1000*‖y-z‖ := by
    by_cases eq : y = z
    · simp [eq]
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans ?_
    linarith only [close y hy, close z hz, support_distance su h.room hy hz eq]
  let G := T w ∘ F
  have root : G 0 = T w x := congrArg (T w) mem.1
  change factor (S w) l a.τ (2^k) G = gateOn (S w) l a.τ (T w x) (2^k)
  by_cases hp : 0 < gateOn (S w) l a.τ (T w x) (2^k)
  · exact (Orbit.factor_on_frame h.spacing.1 ht h.small frame maps rel
      (fun i hi => congrArg (T w) (read i hi)) root hp).1.symm
  have gm : MapsTo G ↑(Concrete.ball (4*2^k+1)) (S w) := by
    rw [img w]
    exact fun i hi => ⟨F i, mem.2.2.1 hi, rfl⟩
  rw [Orbit.factor_off h.spacing.1 ht h.small root (hw.1.comp mem.2.1 mem.2.2.1) gm hp]
  exact le_antisymm (le_min zero_le_one (le_max_left _ _)) (le_of_not_gt hp)

lemma success_at_root (h : Estimates a j p l k e d) (v : a.Valid)
    (sep : separated p a.η Y) (dom : ∀ y ∈ Y, y.1 ∈ p.domain)
    (hx : x ∈ support p Y) (dx : x ∈ p.domain) (C X : Cloud) {D : ℕ}
    (mul : ∀ g f, TwoCuts X (a.R j) e g → TwoCuts X (a.R j) d f →
      TwoCuts X (a.R j) D (fun u => g u * f u)) :
    TwoCuts X (a.R j) D (fun u => success (support p (Run.move p (mobile C u) Y))
      (p.wrap (mobile C u x)) l a.τ a.b k) := by
  rcases gate_orbit h.wide v.2.2.2.2.2.2.1 h.small h.spacing v.2.2.1 h.room sep dom hx C k with
    off | ⟨F, mem, near, eq⟩
  · refine (fixed_cuts X h.one D (left_mem_Icc.mpr zero_le_one)).congr ?_
    filter_upwards [off] with u hu
    obtain ⟨b, eb⟩ := representative p C u dx
    rw [eb]
    exact (hu b).symm
  refine (mul _ _ (h.gate Y sep dom x F mem C X) (h.walls x F near C X).flip).congr ?_
  filter_upwards [eq] with u hu
  obtain ⟨b, eb⟩ := representative p C u dx
  rw [eb]
  exact (hu b).symm

lemma in_support_of_mem (dom : ∀ y ∈ Y, y.1 ∈ p.domain) {y : Plane × Bits} (hy : y ∈ Y) :
    y.1 ∈ support p Y := by
  rw [support_wrap dom, wrap_id (dom _ hy)]
  exact Finset.mem_image_of_mem _ hy

end BitJet

open BitJet

theorem gate_jets (w : Window) :
    ∃ e : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → ∀ U j, (run a U).Spaced j →
    ∀ p : Period, a.radius j ≤ p.L → ∀ Y, separated p a.η Y → (∀ y ∈ Y, y.1 ∈ p.domain) →
    ∀ y ∈ Y, ∀ k ≤ a.topBit j, ∀ C X,
      TwoCuts X (a.R j) e (fun u => (run a U).gate p (Run.move p (mobile C u) Y)
        (p.wrap (mobile C u y.1)) k) := by
  obtain ⟨e, _, he⟩ := estimates w
  refine ⟨e, ?_⟩
  filter_upwards [he] with a jets
  intro n v U j sp p hp Y sep dom y hy k hk C X
  have h := jets n v U j sp p hp k hk
  refine (gate_at_lift h v sep dom (in_support_of_mem dom hy) C X).congr (.of_forall fun u => ?_)
  obtain ⟨b, eb⟩ := BitJet.representative p C u (dom _ hy)
  dsimp only
  rw [eb]
  exact (gate_shift (a := a) p (Run.move p (mobile C u) Y) (shiftSite p C u y.1)
    b h.spacing.1 v.2.2.2.2.2.2.1 h.small k).symm

theorem bit_root_jets (w : Window) :
    ∃ D : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → ∀ U j, (run a U).Spaced j →
    ∀ p : Period, a.radius j ≤ p.L → ∀ Y, separated p a.η Y → (∀ y ∈ Y, y.1 ∈ p.domain) →
    ∀ y ∈ Y, ∀ k ≤ a.topBit j, ∀ C X,
      TwoCuts X (a.R j) D (fun u => (run a U).bit p (Run.move p (mobile C u) Y)
        (p.wrap (mobile C u y.1), y.2) k) := by
  obtain ⟨e, d, he⟩ := estimates w
  obtain ⟨D, product⟩ := cuts_mul e d
  refine ⟨D, ?_⟩
  filter_upwards [he, large_radius w product] with a jets mul
  intro n v U j sp p hp Y sep dom y hy k hk C X
  let r := run a U
  let l := r.spacing (birth a k)
  let Z := fun u => Run.move p (mobile C u) Y
  let x := fun u => p.wrap (mobile C u y.1)
  let g : Fun := fun u => success (support p (Z u)) (x u) l a.τ a.b k
  have cut : TwoCuts X (a.R j) D g := success_at_root (jets n v U j sp p hp k hk)
    v sep dom (in_support_of_mem dom hy) (dom y hy) C X (mul n j X)
  have eq (u : Map) : r.bit p (Z u) (x u, y.2) k = if k ∈ y.2 then g u else 1-g u := by
    simp only [Run.bit, Run.survival, Run.args, List.map_map, Function.comp_def, g, success]
    rfl
  change TwoCuts X (a.R j) D (fun u => r.bit p (Z u) (x u, y.2) k)
  by_cases b : k ∈ y.2
  · exact cut.congr (.of_forall fun u => ((eq u).trans (ite_eq_left b)).symm)
  exact cut.flip.congr (.of_forall fun u => ((eq u).trans (ite_eq_right b)).symm)

end Orient.Swap.Jet

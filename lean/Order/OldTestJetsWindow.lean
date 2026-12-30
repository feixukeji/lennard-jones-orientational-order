import Order.OldTestJetsTrigger
import Order.OldTestJetsFit

noncomputable section
open LJ LJ.Local Set Filter Real Topology
open scoped Classical
namespace Orient.Swap.Jet.OldTest
open Concrete

variable {a : Params} {j : ℕ} {l : ℝ} {p : Period} {z : Plane}
  {Y C M : Cloud} {f F : Patch}

def sites (a : Params) (j : ℕ) (p : Period) (z : Plane) (Y : Cloud) :=
  Y.filter fun x => ‖liftAt p z x.1-z‖ ≤ 2*(3*K₀ a*a.R j)

def factorAt (a : Params) (j : ℕ) (l : ℝ) (p : Period) (z : Plane) (Y M : Cloud)
    (center : Map → Plane) (x : Plane × Bits) (u : Map) :=
  cap (a.cz*a.R j) ‖liftAt p z (particle p M u x).1-center u‖ *
    trigger a l j (support p (Run.move p (mobile M u) Y)) (particle p M u x)

def detectors (a : Params) (j : ℕ) (l : ℝ) (p : Period) (z : Plane) (Y M : Cloud)
    (center : Map → Plane) (u : Map) :=
  cap (a.cz*a.R j) ‖z-center u‖ * (1-∏ x ∈ sites a j p z Y, (1-factorAt a j l p z Y M center x u))

lemma Scale.cz_ok (s : Scale a j l) : WidthOK (a.R j) (a.cz*a.R j) :=
  WidthOK.simple (by linarith only [s.hr])
    ⟨s.cz.1.trans (le_mul_of_one_le_right (by exact (inv_nonneg.mpr (Nat.cast_nonneg _)).trans s.cz.1)
      s.one),mul_le_of_le_one_left (Nat.cast_nonneg _) s.cz.2⟩

private lemma long (s : Scale a j l) (hp : a.radius j ≤ p.L) :
    2*(3*K₀ a*a.R j) < p.L/8 := by
  have pos := mul_pos (zero_lt_one.trans_le (K_large a)) (zero_lt_one.trans_le s.one)
  linarith only [s.room hp,pos]

private lemma site_count (s : Scale a j l) (sep : separated p a.η Y)
    (dom : ∀ y ∈ Y, y.1 ∈ p.domain) (z : Plane) :
    (sites a j p z Y).card ≤ a.R j ^ 3 := by
  let T := sites a j p z Y
  have sub : T ⊆ Y := Finset.filter_subset _ _
  have hs : separated p a.η T := fun x h y k => sep _ (sub h) _ (sub k)
  have hd : ∀ x ∈ T, x.1 ∈ p.domain := fun x h => dom x (sub h)
  change T.card ≤ _
  rw [← Finset.card_image_of_injOn (up_inj (z := z) hd)]
  refine s.rs.card s.num s.valid (z := z) (up_sep hs z) ?_
  intro u hu
  obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp hu
  exact (Finset.mem_filter.mp h).2.trans_eq (by ring)

private lemma near_site (s : Scale a j l) (hp : a.radius j ≤ p.L) (M X : Cloud)
    {x : Plane × Bits} (dom : x.1 ∈ p.domain) (hx : x ∈ sites a j p z Y) :
    V X (a.R j) 2 (fun u => liftAt p z (particle p M u x).1-z) := by
  have b := (Finset.mem_filter.mp hx).2
  have c : ‖liftAt p z x.1-z‖ ≤ (a.R j:ℝ)^2 := by
    rw [pow_two]
    refine b.trans ?_
    linarith only [mul_le_mul_of_nonneg_right s.ksmall (Nat.cast_nonneg (α := ℝ) (a.R j)),
      mul_nonneg (zero_le_one.trans (K_large a)) (Nat.cast_nonneg (α := ℝ) (a.R j))]
  refine V.congr (P := fun u => shiftSite p M u (liftAt p z x.1)-z)
    (shiftSite_coord p M X s.one c) ?_
  filter_upwards [(mobile_limit M).eventually (LocalBound.near_lift (long s hp) dom b)] with u hu
  simp only [particle,shiftSite,liftMotion,wrap_liftAt z dom,hu]

-- Gating at the center removes all distant particles before any derivatives
-- are taken. No estimate on the total number of particles in the period enters.
lemma detect_eq (h : Data a j l p z Y C M f F) :
    let ν := channel a j p z C f
    let center := fun u => centre (a.R j) p (ν u)
    let B := fun u => matrix (a.R j) p (ν u)
    ∀ᶠ u in 𝓝 (id : Map),
      detect a j l p (ν u) (Run.move p (mobile M u) Y) =
      cap (l/100) (frob (B u-(rotP (angle (a.R j) p (ν u)) !₂[l,0],
        rotP (angle (a.R j) p (ν u)) !₂[0,l]))) * detectors a j l p z Y M center u := by
  intro ν center B
  let L := 3*K₀ a*a.R j
  have kp : 30 ≤ K₀ a := by
    unfold K₀
    linarith only [Gen.spacing_pos (Concrete.hn a.w) a.w.hm]
  have lp : 0 < L := by unfold L; have := h.one; positivity
  have far : ∀ᶠ u in 𝓝 (id : Map), ∀ x ∈ Y, x ∉ sites a j p z Y →
      cap L ‖liftAt p z (particle p M u x).1-z‖ = 0 := by
    refine Y.eventually_all.mpr fun x hx => ?_
    by_cases m : x ∈ sites a j p z Y
    · exact .of_forall fun _ hm => (hm m).elim
    have d : 2*L < ‖liftAt p z x.1-z‖ :=
      lt_of_not_ge fun le => m (Finset.mem_filter.mpr ⟨hx,le⟩)
    exact ((mobile_limit M).eventually (LocalBound.far_off (long h.toScale h.hp) lp d)).mono
      fun _ e _ => e
  filter_upwards [far,(mobile_limit M).eventually (separation_near h.valid.2.2.1 h.sep)] with u off ready
  have inj : InjOn (particle p M u) (↑Y : Set (Plane × Bits)) := by
    intro x hx y hy e
    have bits := congrArg Prod.snd e
    exact Prod.ext (ready.1 (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)
      (congrArg Prod.fst e)) bits
  let Z := Run.move p (mobile M u) Y
  let g (x : Plane × Bits) := 1-cap (a.cz*a.R j) ‖liftAt p z x.1-center u‖ *
    trigger a l j (support p Z) x
  have prod : (∏ x ∈ Z, g x) = ∏ x ∈ Y, g (particle p M u x) := Finset.prod_image inj
  unfold detect
  dsimp only
  rw [mul_assoc]
  refine congrArg₂ (· * ·) rfl ?_
  change cap (a.cz*a.R j) ‖z-center u‖ * (1-∏ x ∈ Z, g x) = _
  rw [prod,detectors]
  by_cases on : cap (a.cz*a.R j) ‖z-center u‖ = 0
  · rw [on,zero_mul,zero_mul]
  refine congrArg₂ (· * ·) rfl ?_
  apply congrArg (1-·)
  symm
  change (∏ x ∈ sites a j p z Y, g (particle p M u x)) = _
  refine Finset.prod_subset (Finset.filter_subset _ _) fun x hx out => ?_
  have pos := h.cz_ok.pos h.one
  have vanish : cap (a.cz*a.R j) ‖liftAt p z (particle p M u x).1-center u‖ = 0 := by
    by_contra nz
    apply (one_ne_zero : (1:ℝ) ≠ 0)
    refine Eq.trans ?_ (off x hx out)
    symm
    apply step_one
    refine (one_le_div (by linarith : 0 < 2*L-L)).mpr ?_
    have b := norm_sub_le_norm_sub_add_norm_sub (liftAt p z (particle p M u x).1) (center u) z
    rw [norm_sub_rev (center u)] at b
    unfold L
    linarith only [b,cap_support pos nz,cap_support pos on,
      mul_le_mul_of_nonneg_right h.cz.2 (Nat.cast_nonneg (α := ℝ) (a.R j)),
      mul_le_mul_of_nonneg_right kp (Nat.cast_nonneg (α := ℝ) (a.R j)),
      Nat.cast_nonneg (α := ℝ) (a.R j)]
  simp only [g,vanish,zero_mul,sub_zero]

theorem detector_jets (d : ℕ) : ∃ D : ℕ, ∀ᶠ R : ℝ in atTop,
    ∀ (a : Params) j l (p : Period) (z : Plane) Y M, R = a.R j → Scale a j l → a.radius j ≤ p.L →
      separated p a.η Y → (∀ y ∈ Y, y.1 ∈ p.domain) → TriggerRule a j l p Y M d →
      ∀ X (center : Map → Plane), V X R 5 (fun u => center u-z) →
        RelativeCut X R D (detectors a j l p z Y M center) := by
  obtain ⟨m,cm⟩ := cap_jets 6
  obtain ⟨n,cn⟩ := cuts_mul m d
  obtain ⟨e,ce⟩ := both_jets n 3
  refine ⟨8+m+e,?_⟩
  filter_upwards [cm,cn,ce] with R cap' pair prod
  intro a j l p z Y M eq s hp sep dom tr X center hc
  subst R
  have r : 2 ≤ (a.R j:ℝ) := by linarith only [s.hr]
  have first := cap' X _ ((hc.neg.raise s.one (by decide : 5 ≤ 6))) _ s.cz_ok
  simp only [neg_sub] at first
  refine RelativeCut.mul r first.1 ?_
  let t := factorAt a j l p z Y M center
  have cuts (x) (hx : x ∈ sites a j p z Y) : TwoCuts X (a.R j) n (fun u => 1-t x u) := by
    have xy := (Finset.mem_filter.mp hx).1
    have site := near_site s hp M X (dom x xy) hx
    have rel := (site.raise s.one (by decide : 2 ≤ 5)).sub hc r
    simp only [sub_sub_sub_cancel_right] at rel
    exact (pair X _ _ (cap' X _ rel _ s.cz_ok) (tr x xy X)).flip
  exact (prod _ X (fun x u => 1-t x u) (by exact_mod_cast site_count s sep dom z) cuts).2

end Orient.Swap.Jet.OldTest

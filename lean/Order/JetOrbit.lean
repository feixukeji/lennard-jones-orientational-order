import Order.StarWindow
import Orient.Swap.Loc.Full
import Orient.Rec.Fibre.Tests
import Order.JetOrbitFrame

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

def success (S : Set Plane) (x : Plane) (l τ b : ℝ) (k : ℕ) :=
  gateOn S l τ x (2^k) *
    (1-((lengths (chart S l τ x (2^k)) 0 k).map fun t =>
      wallWeight (Real.sqrt (2^k)*t/b)).prod)

namespace Orbit
open Rec.Fibre (Frame zero_mem)

variable {S D : Set Plane} {l τ ε η : ℝ} {x : Plane} {s k : ℕ} {P F : Patch}
  {V T : Plane → Plane}

-- Periodic translation preserves the entire success probability, including
-- the tests attached to the lexicographically chosen first spoke.
private lemma periodic {a : Params} (hl : 0 < l) (ht : 0 < a.τ) (small : a.τ ≤ 1/1000)
    (p : Period) (Y : Cloud) (x : Plane) (k : ℕ) (b : Lattice) :
    success (support p Y) (x+p.shift b) l a.τ a.b k =
      success (support p Y) x l a.τ a.b k := by
  have view : End.nearView (support p Y) (support p Y) (x+p.shift b) x (10*(2^k:ℕ)*l) := by
    intro z _
    rw [← add_assoc]
    constructor
    · intro h
      simpa only [shift_neg, ← sub_eq_add_neg, add_sub_cancel_right] using support_shift h (-b)
    exact fun h => support_shift h b
  simpa only [End.siteBit, Finset.mem_singleton_self, ↓reduceIte, List.map_map, Function.comp_def,
    success] using End.bit_local hl ht small view {k}

private lemma pull_placement (hx : x ∈ S) (inj : InjOn V S)
    (image : D = V '' S) (m : P ∈ placements D (V x) s) :
    ∃ F ∈ placements S x s, ∀ v ∈ Concrete.ball (4*s+1), V (F v) = P v := by
  let F : Patch := fun v =>
    if v ∈ Concrete.ball (4*s+1) then Function.invFunOn V S (P v) else 0
  have read (v) (hv : v ∈ Concrete.ball (4*s+1)) : F v ∈ S ∧ V (F v) = P v := by
    rw [show F v = Function.invFunOn V S (P v) from ite_eq_left hv]
    exact Function.invFunOn_pos (show P v ∈ V '' S by rw [← image]; exact m.2.2.1 hv)
  refine ⟨F, ⟨?_, ?_, fun _ hv => (read _ hv).1, fun _ hv => ite_eq_right hv⟩,
    fun v hv => (read v hv).2⟩
  · exact inj (read 0 (zero_mem _)).1 hx ((read 0 (zero_mem _)).2.trans m.1)
  intro v hv w hw e
  exact m.2.1 hv hw ((read v hv).2.symm.trans ((congrArg V e).trans (read w hw).2))

private lemma pull_radius (hl : 0 < l) (hs : 1 ≤ s) (frame : Frame D l s P)
    (root : P 0 = V x) (read : ∀ v ∈ Concrete.ball (4*s+1), V (F v) = P v)
    (small : ∀ y, ‖V y-y‖ < ε) (le : ε ≤ l) :
    ∀ i ∈ Concrete.ball (4*s+1), ‖F i-x‖ ≤ 20*s*l := by
  intro i hi
  have bound := End.shift_near hl hs frame root hi
  have left : ‖F i-P i‖ < ε := by rw [← read i hi, norm_sub_rev]; exact small _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P i) _).trans ?_
  linarith only [left, small x, le, bound, norm_sub_le_norm_sub_add_norm_sub (P i) (V x) x,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hl.le]

-- Compare two nearby motions on the support by undoing the first one.
-- Separation turns the uniform displacement bound into relative distortion.
private lemma relative_motion (dis : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → η ≤ ‖x-y‖)
    (image : D = V '' S) (first : ∀ y, ‖V y-y‖ < ε) (second : ∀ y, ‖T y-y‖ < ε)
    (le : 4*ε ≤ 1/1000*η) :
    let H := T ∘ Function.invFunOn V S
    ∀ x ∈ D, ∀ y ∈ D, ‖(H x-H y)-(x-y)‖ ≤ 1/1000*‖x-y‖ := by
  intro H
  have near (z) (hz : z ∈ D) : ‖H z-z‖ ≤ 2*ε := by
    have h := Function.invFunOn_eq (show z ∈ V '' S by rwa [← image])
    let u := Function.invFunOn V S z
    change ‖T u-z‖ ≤ _
    have d : ‖u-z‖ < ε := by
      have e : V u = z := h
      rw [← e, norm_sub_rev]
      exact first u
    exact (norm_sub_le_norm_sub_add_norm_sub _ u _).trans (by linarith only [second u, d])
  intro z hz w hw
  by_cases h : z = w
  · simp [h]
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ?_
  linarith only [near z hz, near w hw, le, dis z hz w hw h]

private lemma compare (hl : 0 < l) (ht : 0 < τ) (small : τ ≤ 1/1000)
    (m : F ∈ placements S x (2^k)) (frame : Frame D l (2^k) P)
    (read : ∀ v ∈ Concrete.ball (4*2^k+1), V (F v) = P v)
    (inj : InjOn V S) (image : D = V '' S)
    (dis : ∀ y ∈ D, ∀ z ∈ D, y ≠ z → η ≤ ‖y-z‖)
    (first : ∀ y, ‖V y-y‖ < ε) (second : ∀ y, ‖T y-y‖ < ε)
    (le : 4*ε ≤ 1/1000*η) (now : InjOn T S) (b : ℝ) :
    let G := T ∘ F
    success (T '' S) (T x) l τ b k = factor (T '' S) l τ (2^k) G *
      (1-((lengths G 0 k).map fun t => wallWeight (Real.sqrt (2^k)*t/b)).prod) := by
  intro G
  have root : G 0 = T x := congrArg T m.1
  by_cases pos : 0 < gateOn (T '' S) l τ (T x) (2^k)
  · let H := T ∘ Function.invFunOn V S
    have maps : MapsTo H D (T '' S) := by
      intro y hy
      exact ⟨_, Function.invFunOn_mem (show y ∈ V '' S by rwa [← image]), rfl⟩
    have eq (v) (hv : v ∈ Concrete.ball (4*2^k+1)) : G v = H (P v) := by
      rw [← read v hv]
      exact congrArg T (inj.leftInvOn_invFunOn (m.2.2.1 hv)).symm
    obtain ⟨gate, perm⟩ := factor_on_frame hl ht small frame maps
      (relative_motion dis image first second le) eq root pos
    have prod := (perm.map (fun t => wallWeight (Real.sqrt (2^k)*t/b))).prod_eq
    rw [success, gate, prod]
  have gi : InjOn G ↑(Concrete.ball (4*2^k+1)) := now.comp m.2.1 m.2.2.1
  have gm : MapsTo G ↑(Concrete.ball (4*2^k+1)) (T '' S) :=
    fun v hv => ⟨F v, m.2.2.1 hv, rfl⟩
  have zero := le_antisymm (le_of_not_gt pos) (le_min zero_le_one (le_max_left _ _))
  rw [success, zero, factor_off hl ht small root gi gm pos, zero_mul, zero_mul]

end Orbit

theorem gate_orbit {a : Params} {p : Period} {Y : Cloud} {x : Plane} {l : ℝ}
    (sc : SpokeScale (wider a)) (ht : 0 < a.τ) (small : a.τ ≤ 1/1000)
    (hl : l ∈ Ioc (0:ℝ) (K₀ a))
    (hη : 0 < a.η) (room : a.η ≤ p.L) (sep : separated p a.η Y)
    (dom : ∀ y ∈ Y, y.1 ∈ p.domain) (hx : x ∈ support p Y) (C : Cloud) (k : ℕ) :
    let s := 2^k
    let S := fun u => support p (Run.move p (mobile C u) Y)
    let T := fun u => shiftSite p C u
    (∀ᶠ u in 𝓝 (id : Map), ∀ b : Lattice, success (S u) (T u x+p.shift b) l a.τ a.b k = 0) ∨
    ∃ F ∈ placements (support p Y) x s,
      (∀ i ∈ Concrete.ball (4*s+1), ‖F i-x‖ ≤ 20*s*l) ∧
      ∀ᶠ u in 𝓝 (id : Map), ∀ b : Lattice,
        let G := T u ∘ F
        success (S u) (T u x+p.shift b) l a.τ a.b k =
          factor (S u) l a.τ s G *
          (1-((lengths G 0 k).map fun t => wallWeight (Real.sqrt (2^k)*t/a.b)).prod) := by
  intro s S T
  let ε := a.τ*l/1000
  have ep : 0 < ε := div_pos (mul_pos ht hl.1) (by norm_num)
  have el : ε ≤ l := by
    unfold ε
    linarith only [hl.1, mul_le_mul_of_nonneg_right small hl.1.le]
  have scale : 4*ε ≤ 1/1000*a.η := by
    have r : 3*(2*a.τ)*K₀ a ≤ a.η := sc.2
    unfold ε
    linarith only [r, mul_le_mul_of_nonneg_left hl.2 ht.le, mul_pos ht hl.1]
  have image (u) : S u = T u '' support p Y := liftMotion_support dom (mobile C u)
  have near : ∀ᶠ u in 𝓝 (id : Map), InjOn (T u) (support p Y) ∧
      separated p a.η (Run.move p (mobile C u) Y) ∧ ∀ y, ‖T u y-y‖ < ε := by
    filter_upwards [(mobile_limit C).eventually (separation_near hη sep), shiftSite_near p C ep]
      with u hu bound
    exact ⟨liftMotion_inj dom hu.1, hu.2, bound⟩
  have periodic (u) (b : Lattice) : success (S u) (T u x+p.shift b) l a.τ a.b k =
      success (S u) (T u x) l a.τ a.b k := Orbit.periodic hl.1 ht small _ _ _ _ _
  by_cases active : ∃ᶠ u in 𝓝 (id : Map), 0 < gateOn (S u) l a.τ (T u x) s
  · right
    obtain ⟨v, on, inj, separated', first⟩ := (active.and_eventually near).exists
    obtain ⟨m, pos⟩ := Rec.Fibre.chart_of_gate hl.1 ht small on
    have frame := Rec.Fibre.frame_of_factor hl.1 ht small m pos.ne'
    obtain ⟨F, mem, read⟩ := Orbit.pull_placement hx inj (image v) m
    have hs : 1 ≤ s := one_le_pow₀ (by decide)
    refine ⟨F, mem, Orbit.pull_radius hl.1 hs frame m.1 read first el, ?_⟩
    have dis : ∀ y ∈ S v, ∀ z ∈ S v, y ≠ z → a.η ≤ ‖y-z‖ :=
      fun _ hy _ hz => support_distance separated' room hy hz
    filter_upwards [near] with u hu
    intro b G
    rw [periodic, image u]
    exact Orbit.compare hl.1 ht small mem frame read inj (image v) dis first hu.2.2 scale hu.1 a.b
  left
  have off : ∀ᶠ u in 𝓝 (id : Map), ¬0 < gateOn (S u) l a.τ (T u x) s :=
    not_frequently.mp active
  filter_upwards [off] with u hu
  intro b
  have zero := le_antisymm (le_of_not_gt hu) (le_min zero_le_one (le_max_left _ _))
  rw [periodic, success]
  exact mul_eq_zero_of_left zero _

end Orient.Swap.Jet

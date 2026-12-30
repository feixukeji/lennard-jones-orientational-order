import Order.LocalHJetsEnergy
import Orient.Swap.End.Gap

/-! Near the identity we may use fixed lifts for all labels within the
retention radius. The displacement of a frozen label is identically zero. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet.LocalBound
open Concrete

variable {p : Period} {z x : Plane} {C A I : Cloud} {η L M : ℝ}

def affine (p : Period) (z : Plane) (C : Cloud) (moving : Bool) (u : Map) (i : Particle) :
    Particle :=
  (liftAt p z i.1 + (if moving = true ∨ i ∈ C then u i.1 - i.1 else 0),i.2)

def rawLift (p : Period) (z : Plane) (u : Map) (i : Particle) : Particle :=
  (liftAt p z (p.wrap (u i.1)),i.2)

def retain (p : Period) (z : Plane) (L : ℝ) (i : Particle) (u : Map) :=
  cap L ‖liftAt p z i.1 + (u i.1 - i.1) - z‖

lemma sites_inj (hη : 0 < η) (hs : separated p η I) :
    InjOn Prod.fst (I : Set Particle) := by
  intro i hi j hj e
  by_contra ne
  have b := (hs _ hi _ hj ne).trans_le (sep_norm ..)
  rw [show i.1 = j.1 from e,sub_self,norm_zero] at b
  exact hη.not_ge b.le

lemma raw_inj (hη : 0 < η) (hs : separated p η C) (z : Plane) :
    ∀ᶠ u in 𝓝 (id : Map), InjOn (rawLift p z u) ↑C := by
  have sep : ∀ᶠ u in 𝓝 (id : Map), ∀ i ∈ C, ∀ j ∈ C, i ≠ j →
      η < sepDist p (p.wrap (u i.1)) (p.wrap (u j.1)) := by
    refine C.eventually_all.mpr fun i hi => C.eventually_all.mpr fun j hj => ?_
    by_cases e : i = j
    · exact .of_forall fun _ ne => (ne e).elim
    exact (near_sep (hs i hi j hj e)).mono fun _ h _ => h
  filter_upwards [sep] with u hu
  intro i hi j hj eq
  have lift : liftAt p z (p.wrap (u i.1)) = liftAt p z (p.wrap (u j.1)) := congrArg Prod.fst eq
  have wrap := congrArg p.wrap lift
  rw [wrap_liftAt _ (wrap_mem ..),wrap_liftAt _ (wrap_mem ..)] at wrap
  by_contra ne
  have b := (hu i hi j hj ne).trans_le (sep_norm ..)
  rw [wrap,sub_self,norm_zero] at b
  exact hη.not_ge b.le

lemma affine_sep (hη : 0 < η) (hs : separated p η I) (z : Plane) (C : Cloud) (moving : Bool)
    (dom : ∀ i ∈ I, i.1 ∈ p.domain) :
    ∀ᶠ u in 𝓝 (id : Map), InjOn (affine p z C moving u) ↑I ∧
      separated none η (I.image (affine p z C moving u)) := by
  let y := affine p z C moving
  have cont (i) : Continuous (fun u => (y u i).1) := by
    unfold y affine
    dsimp only
    split <;> fun_prop
  have ev : ∀ᶠ u in 𝓝 (id : Map), ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      η < ‖(y u i).1 - (y u j).1‖ := by
    refine I.eventually_all.mpr fun i hi => I.eventually_all.mpr fun j hj => ?_
    by_cases e : i = j
    · exact .of_forall fun _ ne => (ne e).elim
    have b : η < ‖(y id i).1 - (y id j).1‖ := by
      have ne := (up_inj (z := z) dom).ne hi hj e
      have d := up_sep hs z _ (Finset.mem_image_of_mem _ hi) _ (Finset.mem_image_of_mem _ hj) ne
      simpa [y,affine,sepDist] using d
    exact (((cont i).sub (cont j)).norm.continuousAt.eventually (lt_mem_nhds b)).mono
      fun _ h _ => h
  filter_upwards [ev] with u hu
  constructor
  · intro i hi j hj e
    by_contra ne
    have d := hu i hi j hj ne
    rw [show y u i = y u j from e,sub_self,norm_zero] at d
    exact hη.not_ge d.le
  intro b hb c hc ne
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
  exact hu i hi j hj (fun h => ne (by rw [h]))

lemma centre_moves (R : ℕ) (p : Period) (z : Plane) (C : Cloud) (moving : Bool)
    (inj : InjOn Prod.fst (I : Set Particle)) :
    Moves (1+1/(R:ℝ)^6) (fun u => centreAt R z I (affine p z C moving u)) := by
  intro o
  by_cases hit : ∃ i : I, i.val.1 = o.1 ∧ (moving = true ∨ i.val ∈ C)
  · obtain ⟨i,hi,active⟩ := hit
    refine Or.inr ⟨i,fun u t => ?_⟩
    funext j
    by_cases e : j = i
    · subst j
      simp only [centreAt,affine,ite_eq_left active,hi,line,Function.update_self,
        Pi.add_apply,Pi.smul_apply,spur,ite_true,axis]
      module
    have ne : j.val.1 ≠ o.1 := fun h => e (Subtype.ext (inj j.property i.property (h.trans hi.symm)))
    simp [centreAt,affine,line,ne,spur,e]
  left
  intro u t
  funext i
  by_cases m : moving = true ∨ i.val ∈ C
  · have ne : i.val.1 ≠ o.1 := fun h => hit ⟨i,h,m⟩
    simp [centreAt,affine,line,ne]
  simp [centreAt,affine,m]

lemma retain_bound {k : ℕ} (shape : Shape M k cutoff) (hm : 1 ≤ M) (hl : 1 ≤ L)
    (X : Cloud) (p : Period) (z : Plane) (i : Particle) :
    Bound X k (retain p z L i) M := by
  have pos := zero_lt_one.trans_le hl
  have le : |L⁻¹| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hl
  refine (cap_bound shape (zero_le_one.trans hm) X i.1 (L⁻¹ • (liftAt p z i.1-z)) le).congr ?_
  refine .of_forall fun u => ?_
  dsimp only [retain,cutoff]
  rw [← smul_add,sub_add_eq_add_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  unfold cap fall
  congr 1
  field_simp

private lemma wrap_offset (p : Period) (z x : Plane) :
    ∃ i, liftAt p z (p.wrap x) = x+p.shift i := by
  obtain ⟨i,hi⟩ := wrap_lift p x
  refine ⟨-liftIndex p (p.wrap x) z - i,?_⟩
  change p.wrap x - p.shift (liftIndex p (p.wrap x) z) = _
  rw [shift_sub,shift_neg,eq_sub_iff_add_eq.mpr hi.symm]
  abel

lemma near_lift (long : 2*L < p.L/8) (dom : x ∈ p.domain) (h : ‖liftAt p z x-z‖ ≤ 2*L) :
    ∀ᶠ u in 𝓝 (id : Map), liftAt p z (p.wrap (u x)) = liftAt p z x + (u x-x) := by
  obtain ⟨i,hi⟩ := wrap_offset p z x
  rw [wrap_id dom] at hi
  have b : ‖id x+p.shift i-z‖ < p.L/8 := by rw [id_eq,← hi]; exact h.trans_lt long
  have cont : Continuous (fun u : Map => ‖u x+p.shift i-z‖) := by fun_prop
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds b)] with u hu
  have t := End.lift_wrap (p := p) (x := u x+p.shift i) (z := z) (le_of_lt hu)
  rw [wrap_periodic] at t
  rw [t,hi]
  abel

lemma far_off (long : 2*L < p.L/8) (hl : 0 < L) (h : 2*L < ‖liftAt p z x-z‖) :
    ∀ᶠ u in 𝓝 (id : Map), cap L ‖liftAt p z (p.wrap (u x))-z‖ = 0 := by
  let d := min (p.L/8-2*L) (‖liftAt p z x-z‖-2*L)
  have dp : 0 < d := lt_min (sub_pos.mpr long) (sub_pos.mpr h)
  have cont : Continuous (fun u : Map => ‖u x-x‖) := by fun_prop
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds
    (show ‖id x-x‖ < d by simpa using dp))] with u hu
  by_contra nonzero
  have b := cap_support hl nonzero
  obtain ⟨i,hi⟩ := wrap_offset p z (u x)
  rw [hi] at b
  have sub := norm_sub_le_norm_sub_add_norm_sub (x+p.shift i) (u x+p.shift i) z
  rw [add_sub_add_right_eq_sub,norm_sub_rev x] at sub
  obtain ⟨l,r⟩ := lt_min_iff.mp (show ‖u x-x‖ < d from hu)
  have e := centered (p := p) (x := x) (z := z) i (by linarith only [l,sub,b])
  rw [e] at r
  linarith only [r,sub,b]

end Orient.Swap.Jet.LocalBound

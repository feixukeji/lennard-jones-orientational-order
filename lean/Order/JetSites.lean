import Order.WeightGerm
import Order.BitJets
import Order.ZeroExtension

/-! The closed spatial bounds needed for derivative estimates follow
from activity arbitrarily close to the reference cloud. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {z : Plane}
  {C A D : Cloud} {o : Bool} {f : Patch} {t : ℝ}

private lemma retained_size {I : Cloud} {u : Map} (ready : Ready p C u)
    (apart : Disjoint (Run.move p u C) A) (s : I ⊆ C) :
    (A ∪ I).card ≤ (A ∪ Run.move p u I).card := by
  have e : (Run.move p u I).card = I.card := Finset.card_image_of_injOn (ready.sub s).pairs
  have d : Disjoint A (Run.move p u I) := apart.symm.mono_right (Finset.image_mono _ s)
  rw [Finset.card_union_of_disjoint d,e]
  exact Finset.card_union_le A I

private lemma selected_fixed {l : ℕ → ℝ} {Y : Cloud} {g : Patch}
    (rs : RefillScale a) (n : Numeric a) (v : a.Valid)
    (pos : 0 < weight a l j p (z,Y,g) A o) :
    (∀ x ∈ A, ‖liftAt p z x.1-z‖ ≤ 2*K₀ a*a.R j) ∧
    (A ∪ retained a j p (z,Y,g)).card ≤ (a.R j)^3 := by
  have hr := Nat.cast_pos.mp (zero_lt_one.trans_le (rs.one n j))
  exact ⟨fun x hx => selected_radius (x := x) (ν := (z,Y,g)) hr pos
    (Finset.mem_union_left _ hx),root_count rs n v pos⟩

lemma fixed_sites (rs : RefillScale a) (n : Numeric a) (v : a.Valid)
    (sep : separated p a.η (C ∪ A)) (dis : Disjoint C A)
    (dom : ∀ x ∈ A, x.1 ∈ p.domain) (lab : f ∈ labels a j C)
    (on : ∃ᶠ u in 𝓝 (id : Map),
      0 < weight a (run a U).spacing j p (moved (run a U) j p z C f u) A o) :
    (∀ x ∈ A, ‖liftAt p z x.1-z‖ ≤ 2*K₀ a*a.R j) ∧
    (A ∪ retained a j p (z,C,f)).card ≤ (a.R j)^3 := by
  obtain ⟨u,pos,ready,_,apart⟩ := (on.and_eventually (mixed_near v.2.2.1 sep dis dom)).exists
  let r := run a U
  obtain ⟨near,b⟩ := selected_fixed (z := z) (Y := Run.move p u C) (g := relabel r j p f u)
    (l := r.spacing) (o := o) (A := A) (p := p) (j := j) rs n v pos
  change (A ∪ retained a j p (moved (run a U) j p z C f u)).card ≤ (a.R j)^3 at b
  have eq : retained a j p (moved (run a U) j p z C f u) =
      Run.move p u (retained a j p (z,C,f)) := BitJet.retained_move (U := U) ready lab z
  rw [eq] at b
  have sub : retained a j p (z,C,f) ⊆ C := Finset.filter_subset _ _
  exact ⟨near,(retained_size ready apart sub).trans b⟩

private lemma closed_lifts {x : Plane} {b : ℝ} (big : b < p.L/8)
    (near : ∃ᶠ u in 𝓝 (id : Map), ‖liftAt p z (p.wrap (u x))-z‖ ≤ b) :
    ‖liftAt p z x-z‖ ≤ b := by
  by_contra! far
  have m : 0 < min (p.L/8-b) (‖liftAt p z x-z‖-b) :=
    lt_min (sub_pos.mpr big) (sub_pos.mpr far)
  have c : Continuous (fun u : Map => ‖x-u x‖) := by fun_prop
  obtain ⟨u,h,dist⟩ := (near.and_eventually (c.continuousAt.eventually
    (gt_mem_nhds (by simpa using m :
      ‖x-id x‖ < min (p.L/8-b) (‖liftAt p z x-z‖-b))))).exists
  change ‖x-u x‖ < min (p.L/8-b) (‖liftAt p z x-z‖-b) at dist
  obtain ⟨i,hi⟩ := close_lift h
  obtain ⟨v,hv⟩ := wrap_lift p (u x)
  have t : ‖x+p.shift (i-v)-z‖ ≤ ‖x-u x‖+b := by
    have e : x+p.shift (i-v)-z = x-u x+(p.wrap (u x)+p.shift i-z) := by
      rw [shift_sub,show x-u x = x-(p.wrap (u x)+p.shift v) from congrArg (x-·) hv]
      abel
    rw [e]
    exact (norm_add_le ..).trans (add_le_add le_rfl hi)
  obtain ⟨a,c⟩ := lt_min_iff.mp dist
  rw [centered (i-v) (by linarith only [t,a] : ‖x+p.shift (i-v)-z‖ ≤ p.L/8)] at c
  linarith only [t,c]

lemma moving_sites (rs : RefillScale a) (n : Numeric a) (s : LocalScale a)
    (hp : a.radius j ≤ p.L)
    (on : ∃ᶠ u in 𝓝 (id : Map),
      0 < (run a U).refill j p (moved (run a U) j p z C f u) (Run.move p u D)) :
    ∀ x ∈ D, ‖liftAt p z x.1-z‖ ≤ 2*K₀ a*a.R j := by
  intro x hx
  let r := run a U
  let b := 2*K₀ a*a.R j
  have hr := Nat.cast_pos.mp (zero_lt_one.trans_le (rs.one n j))
  have big : b < p.L/8 := by
    unfold b
    linarith only [(period_bounds n s hp).2.2.2.1,
      mul_pos (zero_lt_one.trans_le (K_large a)) (zero_lt_one.trans_le (rs.one n j))]
  apply closed_lifts big
  refine on.mono fun u h => ?_
  exact selected_radius (a := a) (j := j) (o := false) (l := r.spacing) (p := p)
      (x := (p.wrap (u x.1),x.2))
      (ν := moved r j p z C f u) (A := Run.move p u D) hr h
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))

lemma active_old (hc : (run a U).sectorOK j p C) (hz : z ∈ p.domain)
    (on : ∃ᶠ u in 𝓝 (id : Map), raw (run a U) j p z t C D f A u ≠ 0) :
    let r := run a U
    (∃ᶠ u in 𝓝 (id : Map), 0 < weight a r.spacing j p (moved r j p z C f u) A true) ∧
    (∃ᶠ u in 𝓝 (id : Map), 0 < r.refill j p (moved r j p z C f u) (Run.move p u D)) := by
  intro r
  refine ⟨on.mono fun u hu => ?_,on.mono fun _ h => (raw_on hc hz h).2.2⟩
  have old := (raw_on hc hz hu).2.1
  by_contra! no
  exact old.not_ge (div_nonpos_of_nonpos_of_nonneg no
    (add_nonneg zero_le_one (prelim_nonneg ..)))

end Orient.Swap.Jet

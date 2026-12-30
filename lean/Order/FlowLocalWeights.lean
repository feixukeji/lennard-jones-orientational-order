import Order.FlowLocalBase

/-! Extend each sum by zero to all patches. Only a nonzero summand has to
transport its completion, including the discrete incidence conditions. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Evo.FlowLocal
open Concrete Swap Swap.Jet

structure Selected (a : Params) (j : ℕ) (p : Period) (z : Plane) (C A : Cloud) (f : Patch) :
    Prop where
  ok : CloudOK a p (C ∪ A)
  dis : Disjoint C A
  lab : f ∈ labels a j C
  near : Near a j p z A
  collar : Collar a j p z f

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {z : Plane}
  {C E A : Cloud} {o : Bool} {f F : Patch}

lemma Collar.inside (b : Collar a j p z f) (hr : 0 < a.R j) {x : Plane}
    (in' : x ∈ polygon a j p (z,C,f)) : Close p z (2*K₀ a*a.R j) x := by
  refine close_lift (inside_radius (by omega : 0 < 5*a.R j) in'.2 ?_)
  exact fun v hv => b v (Stable.boundary_band hv)

private lemma live_selected (q : Data a U j p)
    (act : Stable.Active a (run a U).spacing j p (z,C,f) A o F) :
    Selected a j p z C A f := by
  have b : Collar a j p z f := by
    intro i hi
    have e : F i = liftAt p z (f i) := act.good.2.2.2.2.2.1 i hi
    rw [← e]
    exact act.collar hi
  have na : Near a j p z A := fun x hx => b.inside q.pos (act.good.2.2.2.1 x hx)
  exact ⟨⟨act.good.1,act.dom⟩,act.good.2.1,act.good.2.2.1,na,b⟩

lemma Data.selected (q : Data a U j p)
    (on' : weight a (run a U).spacing j p (z,C,f) A o ≠ 0) : Selected a j p z C A f := by
  have nn : 0 ≤ weight a (run a U).spacing j p (z,C,f) A o := by
    rw [Jet.weight_eq]
    exact le_max_left _ _
  obtain ⟨F,g,onF⟩ := live_exists (lt_of_le_of_ne nn on'.symm)
  exact live_selected (F := F) (o := o) q ⟨q.size,q.small,q.long,q.valid.2.2.1,g,onF⟩

private lemma live_completion (h : Pair a j p z C E) (q : Data a U j p)
    (act : Stable.Active a (run a U).spacing j p (z,C,f) A o F) :
    F ∈ completions a j p (z,E,f) A o := by
  have sel := live_selected q act
  have na := sel.near
  have b := sel.collar
  have g := h.add q na sel.ok
  have close (v) (hv : v ∈ extend (patch (a.R j) o)) : ‖F v-z‖ ≤ nearRadius a j := by
    have k := zero_lt_one.trans_le (K_large a)
    exact (act.radius hv).trans (by unfold nearRadius; gcongr; norm_num)
  obtain ⟨_,dis,lab,ina,out,fix,assigned,cover,pad,inj,emb,orient⟩ := act.good
  refine ⟨g.right.sep,h.disjoint na dis,h.labels b lab,ina,?_,fix,?_,cover,pad,inj,?_,orient⟩
  · intro x hx
    refine ⟨h.right.dom x hx,fun bad => ?_⟩
    exact (out x ((h.agree x (within (b.inside q.pos bad))).mpr hx)).2 bad
  · intro v hv
    obtain ⟨x,hx,e,rest⟩ := assigned v hv
    have near : Close p z (nearRadius a j) x.1 := close_lift (by rw [e]; exact close _ hv)
    exact ⟨x,(g.agree x near).mp hx,e,rest⟩
  exact embedded_local g.agree (fun v hv => close v (Finset.mem_union_left _ hv)) emb

private lemma live_term (h : Pair a j p z C E) (q : Data a U j p)
    (act : Stable.Active a (run a U).spacing j p (z,C,f) A o F) :
    chartTerm a (run a U).spacing j p (z,C,f) A o F =
      chartTerm a (run a U).spacing j p (z,E,f) A o F := by
  let l := (run a U).spacing
  have stars (lo hi : ℝ) (v) (hv : v ∈ patch (a.R j) o) :
      Concrete.star (Concrete.support p (C ∪ A)) (l j) lo hi 1.3 (F v) (fun k => F (v+eu k)) =
      Concrete.star (Concrete.support p (E ∪ A)) (l j) lo hi 1.3 (F v) (fun k => F (v+eu k)) := by
    have near : ‖F v-z‖ ≤ nearRadius a j - 2*l j := by
      have d : ‖F v-z‖ ≤ 35*K₀ a*a.R j := act.radius (Finset.mem_union_left _ hv)
      have b : l j ≤ K₀ a*a.R j := act.length_le
      unfold nearRadius
      linarith only [d,b,act.size.pos]
    exact star_eq act.size.pos (by norm_num) ((h.union_agree A).near (close_zero near)) _
  cases o
  · exact congrArg (fun u : ℝ => _ * u * 1)
      (Finset.prod_congr rfl (stars (a.τ/10) (a.τ/8)))
  have t : centreTerm a l j p C A f z z F ≠ 0 := act.on'
  have center := (term_range q.size.τ (q.one j) act.spacing t).1
  have ag : Swap.Agree p z (reach a j) (C ∪ A) (E ∪ A) :=
    fun x hx => by simp only [Finset.mem_union,h.restrict x hx]
  have prod := clients (l := l) q.size.τ (q.one j) act.spacing ag center
  have e : centre (a.R j) p (z,E,f) = centre (a.R j) p (z,C,f) := rfl
  change centreTerm a l j p C A f z z F = centreTerm a l j p E A f z z F
  simp only [centreTerm,e,prod,Finset.prod_congr rfl (stars (a.τ/2) a.τ)]
  rfl

private def piece (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (z : Plane)
    (C A : Cloud) (f : Patch) (o : Bool) :=
  (completions a j p (z,C,f) A o).indicator (chartTerm a l j p (z,C,f) A o)

private lemma piece_transfer (h : Pair a j p z C E) (q : Data a U j p)
    (on' : piece a (run a U).spacing j p z C A f o F ≠ 0) :
    piece a (run a U).spacing j p z C A f o F = piece a (run a U).spacing j p z E A f o F := by
  have g : F ∈ completions a j p (z,C,f) A o :=
    Classical.byContradiction fun bad => on' (indicator_of_notMem bad _)
  rw [piece,indicator_of_mem g] at on'
  have act : Stable.Active a (run a U).spacing j p (z,C,f) A o F :=
    ⟨q.size,q.small,q.long,q.valid.2.2.1,g,on'⟩
  rw [piece,piece,indicator_of_mem g,indicator_of_mem (live_completion h q act)]
  exact live_term h q act

lemma Pair.weight (h : Pair a j p z C E) (q : Data a U j p) (A : Cloud) (f : Patch) (o : Bool) :
    weight a (run a U).spacing j p (z,C,f) A o = weight a (run a U).spacing j p (z,E,f) A o := by
  let l := (run a U).spacing
  rw [Jet.weight_eq,Jet.weight_eq,tsum_subtype _ (chartTerm a l j p (z,C,f) A o),
    tsum_subtype _ (chartTerm a l j p (z,E,f) A o)]
  refine congrArg (max (0:ℝ)) (tsum_congr fun F => ?_)
  by_cases c : piece a l j p z C A f o F = 0
  · by_cases e : piece a l j p z E A f o F = 0
    · exact c.trans e.symm
    exact (piece_transfer h.symm q e).symm
  exact piece_transfer h q c

lemma Pair.old (h : Pair a j p z C E) (q : Data a U j p) (A : Cloud) (f : Patch) :
    (run a U).old j p (z,C,f) A = (run a U).old j p (z,E,f) A := by
  change Concrete.old a (run a U).spacing j p (z,C,f) A =
    Concrete.old a (run a U).spacing j p (z,E,f) A
  simp only [Concrete.old,← h.weight q A f true]
  by_cases off : Concrete.weight a (run a U).spacing j p (z,C,f) A true = 0
  · rw [off,zero_div,zero_div]
  have sel := q.selected off
  have g := h.add q sel.near sel.ok
  have eq := prelim_local q.size.τ (q.one j) (spacing_range q.valid q.spaced le_rfl)
    g.restrict g.left.sep g.right.sep g.left.dom g.right.dom
  rw [eq]

end Orient.Evo.FlowLocal

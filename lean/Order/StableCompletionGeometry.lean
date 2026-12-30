import Order.JetChoice
import Orient.Swap.End.Gap
import Orient.Swap.Loc.Roots

/-! Uniform room and spoke bounds for either kind of active completion. -/
noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet.Stable
open Concrete

structure Active (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (ν : Channel)
    (A : Cloud) (o : Bool) (F : Patch) : Prop where
  size : FillSize a j (l j)
  tau : a.τ ≤ 1/1000
  long : 1000*K₀ a*a.R j ≤ p.L
  eta : 0 < a.η
  good : F ∈ completions a j p ν A o
  on' : chartTerm a l j p ν A o F ≠ 0

structure Shift (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (ν : Channel)
    (A : Cloud) (o : Bool) (F : Patch) (u : Map) : Prop extends Active a l j p ν A o F where
  small : ∀ x ∈ ν.2.1 ∪ A, ‖u x.1-x.1‖ ≤ l j/10000
  ready : Ready p (ν.2.1 ∪ A) u

variable {a : Params} {l : ℕ → ℝ} {j : ℕ} {p : Period} {ν : Channel}
  {A : Cloud} {o : Bool} {F : Patch} {u : Map} {v : Lattice} {x : Plane}

lemma band_patch (o : Bool) (h : v ∈ band a j) : v ∈ patch (a.R j) o := by
  obtain ⟨lo,hi⟩ := h
  cases o
  · exact refill_patch.mpr hi
  exact in_patch (by omega) (by omega)

lemma boundary_band (h : v ∈ Concrete.boundary (5*a.R j)) : v ∈ band a j :=
  ⟨(boundary_iff.mp h).ge,by rw [boundary_iff.mp h]; omega⟩

lemma boundary_ext (o : Bool) (h : v ∈ Concrete.boundary (5*a.R j)) :
    v ∈ extend (patch (a.R j) o) := Finset.mem_union_left _ (band_patch o (boundary_band h))

namespace Active
variable (h : Active a l j p ν A o F)
include h

lemma rp : 0 < a.R j := by have := h.size.big; omega
lemma one : 1 ≤ (a.R j:ℝ) := by exact_mod_cast h.rp
lemma spacing : l j ∈ Ioc (0:ℝ) (K₀ a) :=
  ⟨h.size.pos,by linarith only [h.size.upper,h.size.pos]⟩
lemma length_le : l j ≤ K₀ a*a.R j := (reach_ge h.one h.spacing).2
lemma dom : ∀ x ∈ ν.2.1 ∪ A, x.1 ∈ p.domain := completion_dom h.good

lemma support_mem (hv : v ∈ extend (patch (a.R j) o)) : F v ∈ support p (ν.2.1 ∪ A) := by
  obtain ⟨x,hx,e,_⟩ := h.good.2.2.2.2.2.2.1 v hv
  rw [← e]
  exact in_support hx (h.dom _ hx) _

lemma stars (hv : v ∈ patch (a.R j) o) :
    ∃ lo hi : ℝ, lo < hi ∧ hi ≤ 1/1000 ∧
      Concrete.star (support p (ν.2.1 ∪ A)) (l j) lo hi 1.3 (F v)
        (fun i => F (v+eu i)) ≠ 0 := by
  have ht := h.size.τ.τ.1
  cases o
  · have on' : refillTerm a l j p ν A F ≠ 0 := h.on'
    exact ⟨a.τ/10,a.τ/8,by linarith,by linarith [h.tau],
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul on')) v hv⟩
  have on' : centreTerm a l j p ν.2.1 A ν.2.2 ν.1 ν.1 F ≠ 0 := h.on'
  exact ⟨a.τ/2,a.τ,by linarith,h.tau,
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul on')) v hv⟩

lemma edge (hv : v ∈ patch (a.R j) o) (i : Fin 6) :
    0.999*l j ≤ ‖F (v+eu i)-F v‖ ∧ ‖F (v+eu i)-F v‖ ≤ 1.001*l j := by
  obtain ⟨lo,hi,lt,small,star⟩ := h.stars hv
  have on' := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul star) i (Finset.mem_univ _)
  have e := (fall_lt lt (left_ne_zero_of_mul (left_ne_zero_of_mul on'))).trans_le small
  have hl := h.size.pos
  rw [err,div_sub_one (by positivity),abs_div,abs_of_pos (by positivity : 0 < (l j)^2)] at e
  have b := abs_lt.mp ((div_lt_iff₀ (by positivity : 0 < (l j)^2)).mp e)
  exact ⟨le_of_sq_le_sq (by nlinarith [b.1]) (norm_nonneg _),
    le_of_sq_le_sq (by nlinarith [b.2]) (by positivity)⟩

lemma area (hv : v ∈ patch (a.R j) o) (i : Fin 6) :
    (l j)^2/2 < Local.cross (F (v+eu i)-F v) (F (v+eu (i+1))-F v) := by
  obtain ⟨lo,hi,_,_,star⟩ := h.stars hv
  have on' := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul star) i (Finset.mem_univ _)
  have hl := h.size.pos
  by_contra! bad
  apply right_ne_zero_of_mul on'
  apply step_zero
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  exact sub_nonpos.mpr ((div_le_iff₀ (by positivity : 0 < (l j)^2)).mpr (by linarith))

lemma distant (hv : v ∈ patch (a.R j) o) (hx : x ∈ support p (ν.2.1 ∪ A)) (ne : x ≠ F v) :
    0.999*l j ≤ ‖x-F v‖ := by
  obtain ⟨_,_,_,_,star⟩ := h.stars hv
  by_contra! bad
  obtain ⟨i,eq⟩ := star_exhaust h.size.pos star hx ne (by linarith [h.size.pos])
  rw [← eq] at bad
  exact bad.not_ge (h.edge hv i).1

lemma collar (hv : v ∈ band a j) : ‖F v-ν.1‖ ≤ 2*K₀ a*a.R j := by
  have mem := Finset.mem_filter.mpr ⟨band_patch o hv,hv⟩
  have test : cap (K₀ a*a.R j) ‖F v-ν.1‖ ≠ 0 := by
    cases o
    · have on' : refillTerm a l j p ν A F ≠ 0 := h.on'
      exact Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul on')) v mem
    have on' : centreTerm a l j p ν.2.1 A ν.2.2 ν.1 ν.1 F ≠ 0 := h.on'
    exact Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul on')) v mem
  have kp := zero_lt_one.trans_le (K_large a)
  have rp := h.rp
  rw [mul_assoc]
  exact cap_support (by positivity) test

lemma radius (hv : v ∈ extend (patch (a.R j) o)) :
    ‖F v-ν.1‖ ≤ 35*K₀ a*a.R j := by
  have lp := h.size.pos
  have le := h.length_le
  cases o
  case true =>
    have on' : centreTerm a l j p ν.2.1 A ν.2.2 ν.1 ν.1 F ≠ 0 := h.on'
    have b := (term_range h.size.τ h.one h.spacing on').2 v hv
    unfold reach at b
    linarith
  have near (w) (hw : w ∈ patch (a.R j) false) : ‖F w-ν.1‖ ≤ 2*K₀ a*a.R j := by
    by_cases e : 5*a.R j ≤ rad w
    · exact h.collar ⟨e,refill_patch.mp hw⟩
    obtain ⟨x,_,eq,mem,_⟩ := h.good.2.2.2.2.2.2.1 w (Finset.mem_union_left _ hw)
    rw [← eq]
    have hn := h.rp
    refine inside_radius (by omega : 0 < 5*a.R j)
      (h.good.2.2.2.1 _ (mem.mpr (lt_of_not_ge e))).2 ?_
    intro i hi
    have b := boundary_band (a := a) (j := j) hi
    rw [Function.comp_apply,← h.good.2.2.2.2.2.1 _ b]
    exact h.collar b
  rcases Finset.mem_union.mp hv with m|m
  · linarith [near _ m]
  obtain ⟨⟨w,i⟩,mem,rfl⟩ := Finset.mem_image.mp m
  have g := (Finset.mem_product.mp mem).1
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F w) _).trans
    (by dsimp; linarith [(h.edge g i).2,near w g])

end Active
end Orient.Swap.Jet.Stable

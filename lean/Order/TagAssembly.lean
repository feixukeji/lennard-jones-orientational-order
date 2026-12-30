import Order.TagCount
import Order.TagCoverage
import Order.TagWeight
import Order.CollectShells

/-! The chart sum and its missing physical shells partition exactly
the mobile part of the truncated interaction on the period. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l R t T : ℝ} {a : Params}
  (G : Net b p y l a.analytic) {v : Copies b}

theorem partition_pairs (hl : 0 < l) (hi : l ≤ 1) (hq : a.analytic ≤ 1/100)
    (cover : TightCoverage a.analytic) (hr : 1 ≤ R) (buf : 64*R ≤ (a.buffer:ℝ))
    (ok : Buffered a p b y l) (card : (b.placed p y).card = b.fixed+b.free)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (pin : b.K.Nonempty)
    (choice : Root.LiftChoice p b y v t) (hp : 8*t ≤ p.L) (width : p.L ≤ 16*t)
    (big : 2*R*l ≤ t) (hT : 1 ≤ T) (small : T ≤ R*l/4)
    {m : ℕ} (stop : 2*t ≤ T*2^m) :
    (∀ k, (G.missing v R t T k).valid p y (T*2^k)) ∧
      G.pairs true a R (G.farList R t) m (G.missing v R t T) = selected a p b y v t := by
  obtain ⟨hit,cap⟩ := G.tag_count hl hq cover hr buf ok card choice hp big
  have start (e) (he : e ∈ bonds p b y v t) (missing : G.multiplicity R t e < 6) :
      T ≤ ‖vectorAt p b y v e‖ := by
    by_contra! h
    have dist := h.le.trans small
    have room := G.small_room hl hr buf ok (mem_filter.mp he).2.2.1 dist
    have size : R ≤ t/(2*l) := (le_div_iff₀ (by positivity)).mpr (by linarith only [big])
    exact missing.not_ge (G.tag_coverage hl hq cover card hr size he dist room R)
  constructor
  · intro k e h
    obtain ⟨he,miss,len⟩ := mem_filter.mp h
    have near : closePin p b y (T*2^k) e.1 ∧ closePin p b y (T*2^k) e.2 := by
      by_contra far
      obtain ⟨r,one,le,dist,depth⟩ :=
        G.far_room hl hi fixed pin width (hT.trans (start e he miss)) len.2 far
      exact miss.not_ge (G.tag_coverage hl hq cover card one le he dist depth R)
    refine ⟨?_,len,near⟩
    change G.uncovered R t e ∈ Set.Icc (0:ℝ) 1
    have h₆ : (G.multiplicity R t e:ℝ) ≤ 6 := by exact_mod_cast cap e
    unfold uncovered
    exact ⟨by linarith only [h₆],sub_le_self _ (by positivity)⟩
  funext u
  rw [pairs,ite_eq_left rfl,G.collect_shells (zero_lt_one.trans_le hT) stop
    (fun e _ => cap e) start,G.tag_weight card hit,← add_div,← sum_add_distrib,selected]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  unfold uncovered
  ring

end Orient.Vib.Pinned.Net

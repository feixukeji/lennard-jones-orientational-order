import Order.GraphLists
import Order.ShortGraph
import Order.DeepPairs

/-! Uniform coercivity for both kinds of differences on all the pairs
that are indexed by lattice offsets. Arbitrary subsets of the longer
directed pairs are allowed. The depth condition for those pairs refers
only to vertices without a complete star. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
namespace Orient.Vib.Pinned
open Concrete

namespace Net
variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ} (G : Net b p y l q)

def routedPairs (phys : Bool) (a : Params) (R : ℝ)
    (I : G.Sites → Finset Lattice) (u : b.Space) :=
  G.short phys a R u + G.long phys a I u

def smooth (phys : Bool) (a : Params) (R : ℝ) (I : G.Sites → Finset Lattice)
    (U : Correction) (n : ℕ) (u : b.Space) :=
  G.routedPairs phys a R I u + G.lists phys a U n u

def cutLists (R : ℝ) (I : G.Sites → Finset Lattice) :=
  ∀ i, ∀ v ∈ I i, R < ‖pt v‖ ∧ G.routed i v

def bounds (phys : Bool) (c C : ℝ) (F : b.Space → ℝ) :=
  ContDiff ℝ 2 F ∧ ∀ u v, c*G.gradient phys v ≤ Mod.D₂ F u v v ∧
    Mod.D₂ F u v v ≤ C*G.gradient phys v

lemma add_bound {phys : Bool} {c C ε : ℝ} {F H : b.Space → ℝ}
    (h : G.bounds phys c C F) (s : ContDiff ℝ 2 H)
    (e : ∀ u v, |Mod.D₂ H u v v| ≤ ε*G.gradient phys v) :
    G.bounds phys (c-ε) (C+ε) (fun u => F u + H u) := by
  refine ⟨h.1.add s, fun u v => ?_⟩
  rw [Mod.hess_add h.1 s]
  obtain ⟨a,b⟩ := h.2 u v
  obtain ⟨x,y⟩ := abs_le.mp (e u v)
  constructor <;> linarith only [a,b,x,y]

lemma bounds.mono {phys : Bool} {c C d D : ℝ} {F : b.Space → ℝ}
    {G : Net b p y l q} (h : G.bounds phys c C F) (hd : d ≤ c) (hD : C ≤ D) :
    G.bounds phys d D F := by
  refine ⟨h.1,fun u v => ?_⟩
  have n := G.gradient_nn phys v
  exact ⟨(mul_le_mul_of_nonneg_right hd n).trans (h.2 u v).1,
    (h.2 u v).2.trans (mul_le_mul_of_nonneg_right hD n)⟩

end Net

theorem routed_forms (w : Window) :
    ∃ r c C : ℝ, 1 ≤ r ∧ 0 < c ∧ 0 < C ∧ ∀ R ≥ r, ∀ᶠ a in table w,
      ∀ l ∈ FinVol.interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
        (G : Net b p y l a.analytic), Buffered a p b y l →
      b.K = univ.image (fun j => p.wrap (b.pin j)) →
      ∀ phys I, G.cutLists R I → G.bounds phys c C (G.routedPairs phys a R I) ∧
        ∀ U L, Regular a.η L U → PlaneNorm a.η U a.normBudget →
          ∀ n, G.bounds phys c C (G.smooth phys a R I U n) := by
  obtain ⟨c,C,hc,hC,sh⟩ := short_graph w
  have small : 0 < c/4 := by positivity
  obtain ⟨r,hr,lo⟩ := Net.long_bound w small
  refine ⟨r,c/2,C+c,hr,by positivity,by positivity,fun R large => ?_⟩
  filter_upwards [sh R (hr.trans large),lo,Net.lists_bound w small,analytic_range w,
    tight_range w] with a H J L lim tc
  intro l mem b p y G buf fixed phys I chosen
  have pos : 0 < l := by linarith only [base_le mem,base_pos a.w]
  have short : G.bounds phys c C (G.short phys a R) := H l mem buf G phys
  have len (i) (v) (hv : v ∈ I i) := G.routed_length pos lim.1 tc phys i v
    ((hr.trans large).trans (chosen i v hv).1.le) (chosen i v hv).2
  obtain ⟨sm,est⟩ := J l mem G phys I
    (fun i v hv => ⟨large.trans_lt (chosen i v hv).1,len i v hv⟩)
  have pairs : G.bounds phys (c-c/4) (C+c/4) (G.routedPairs phys a R I) :=
    G.add_bound short sm est
  refine ⟨pairs.mono (by linarith) (by linarith),fun U D reg norm n => ?_⟩
  have good (i) : Good l a.analytic (lifted b p y) (p.wrap (y i)) := by
    simpa only [G.ext.positions] using G.ext.good (G.ext.map i)
  obtain ⟨smooth,fee⟩ := L U D reg norm l mem G fixed good phys n
  exact (G.add_bound pairs smooth fee).mono (by linarith) (by linarith)

theorem mean_forms (w : Window) :
    ∃ r c C : ℝ, 1 ≤ r ∧ 0 < c ∧ 0 < C ∧ ∀ R ≥ r, ∀ᶠ a in table w,
      a ∈ D.range → a.Valid → a.Cold → ∀ U, a.Thin U →
      let run := D.run a U
      let B := D.book a U
      ∀ j, run.Input j → ∀ γ, 0 < γ → γ < 1 → ∀ p (b : Record) Q,
      b.lift ∈ B.piece run γ j p b → OnPiece B run γ j p b Q →
      let y := ∫ x, x ∂Q
      ∃ G : Net b p y (run.spacing j) a.analytic, ∀ phys I, G.cutLists R I →
        G.bounds phys c C (G.routedPairs phys a R I) ∧
        ∀ n, G.bounds phys c C (G.smooth phys a R I (run.U j) n) := by
  obtain ⟨r,c,C,hr,hc,hC,est⟩ := routed_forms w
  refine ⟨r,c,C,hr,hc,hC,fun R large => ?_⟩
  filter_upwards [est R large,analytic_range w,FinVol.domains w,free_uniform w,lemma42 w]
    with a h lim dom free code
  intro num val cold U hu run B j inp γ lo hi p b Q piece onP y
  have s := (free num val cold U hu j inp).2
  have enc := code num val cold U hu j s
  have mem : run.spacing j ∈ spacings a := Set.mem_image_of_mem _ (s.1 j le_rfl).1
  have m := dom.margin _ (dom.extend mem)
  have pos : 0 < run.spacing j := by linarith only [m.gap,m.eta]
  obtain ⟨buf,⟨G⟩⟩ := mean_net enc lo hi piece onP pos m.eta lim.2
  have fixed := (mean_geometry enc lo hi piece onP pos lim.1 lim.2).2.2.1
  have ok := h _ (dom.extend mem) G buf fixed
  refine ⟨G,fun phys I cut => ⟨(ok phys I cut).1,?_⟩⟩
  refine (ok phys I cut).2 _ _ (inp.1 j le_rfl).1 ?_
  intro d hd le k x σ o ho
  exact (Root.plane_norm (inp.1 j le_rfl) d hd le k x σ o ho).trans
    (mul_le_mul_of_nonneg_right (budget_le val.2.2.2.2.2.2.2.2.2.2.1 j).2 (tree_nonneg none x o))

end Orient.Vib.Pinned

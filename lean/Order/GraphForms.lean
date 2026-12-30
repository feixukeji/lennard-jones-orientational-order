import Order.HoleForms

/-! Uniform Hessian bounds on an encoded fibre. The two cutoffs are in
different units: R is a lattice radius and T is a physical distance. -/
noncomputable section
open LJ Real Finset Filter MeasureTheory
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l q : ℝ}

def Net.pairs (G : Net b p y l q) (phys : Bool) (a : Params) (R : ℝ)
    (I : G.Sites → Finset Lattice) (m : ℕ) (S : ℕ → Shell b) (u : b.Space) :=
  G.routedPairs phys a R I u + if phys then extras a p y m S u else 0

def Net.model (G : Net b p y l q) (phys : Bool) (a : Params) (R : ℝ)
    (I : G.Sites → Finset Lattice) (m : ℕ) (S : ℕ → Shell b)
    (U : Correction) (n : ℕ) (u : b.Space) :=
  G.pairs phys a R I m S u + G.lists phys a U n u

theorem graph_forms (w : Window) :
    ∃ r t c C : ℝ, 1 ≤ r ∧ 1 ≤ t ∧ 0 < c ∧ 0 < C ∧ ∀ R ≥ r, ∀ᶠ a in table w,
      ∀ l ∈ FinVol.interval a.w, ∀ {b : Record} {p : Period} {y : b.Space}
        (G : Net b p y l a.analytic), Buffered a p b y l →
      (b.placed p y).card = b.fixed + b.free → separated p a.η (b.placed p y) →
      b.K = univ.image (fun j => p.wrap (b.pin j)) →
      ∀ T ≥ t, ∀ m : ℕ, ∀ S : ℕ → Shell b, (∀ k < m, (S k).valid p y (T*2^k)) →
      ∀ phys I, G.cutLists R I → G.bounds phys c C (G.pairs phys a R I m S) ∧
        ∀ U L, Regular a.η L U → PlaneNorm a.η U a.normBudget →
          ∀ n, G.bounds phys c C (G.model phys a R I m S U n) := by
  obtain ⟨r,c,C,hr,hc,hC,route⟩ := routed_forms w
  obtain ⟨t,ht,tail⟩ := extras_bound w (half_pos hc)
  refine ⟨r,t,c-c/2,C+c/2,hr,ht,by linarith,by positivity,fun R large => ?_⟩
  filter_upwards [route R large,tail] with a core rest
  intro l mem b p y G buf card sep fixed T hT m S valid phys I cut
  obtain ⟨pairs,model⟩ := core l mem G buf fixed phys I cut
  have apply_extra {F : b.Space → ℝ} (h : G.bounds phys c C F) :
      G.bounds phys (c-c/2) (C+c/2) (fun u => F u +
        if phys then extras a p y m S u else 0) := by
    cases phys
    · simpa using h.mono (d := c-c/2) (D := C+c/2) (by linarith) (by linarith)
    obtain ⟨sm,fee⟩ := rest l mem G buf card sep fixed T hT m S valid
    exact G.add_bound h sm fee
  refine ⟨apply_extra pairs,fun U L reg norm n => ?_⟩
  unfold Net.model Net.pairs
  simpa only [Net.smooth,add_right_comm] using
    apply_extra (model U L reg norm n)

theorem mean_graph (w : Window) :
    ∃ r t c C : ℝ, 1 ≤ r ∧ 1 ≤ t ∧ 0 < c ∧ 0 < C ∧ ∀ R ≥ r, ∀ᶠ a in table w,
      a ∈ D.range → a.Valid → a.Cold → ∀ U, a.Thin U →
      let run := D.run a U
      let B := D.book a U
      ∀ j, run.Input j → ∀ γ, 0 < γ → γ < 1 → ∀ p (b : Record) Q,
      b.lift ∈ B.piece run γ j p b → OnPiece B run γ j p b Q →
      let y := ∫ x, x ∂Q
      ∃ G : Net b p y (run.spacing j) a.analytic, ∀ T ≥ t, ∀ m : ℕ, ∀ S : ℕ → Shell b,
        (∀ k < m, (S k).valid p y (T*2^k)) →
        ∀ phys I, G.cutLists R I → G.bounds phys c C (G.pairs phys a R I m S) ∧
          ∀ n, G.bounds phys c C (G.model phys a R I m S (run.U j) n) := by
  obtain ⟨r,t,c,C,hr,ht,hc,hC,est⟩ := graph_forms w
  refine ⟨r,t,c,C,hr,ht,hc,hC,fun R large => ?_⟩
  filter_upwards [est R large,analytic_range w,FinVol.domains w,free_uniform w,lemma42 w]
    with a h lim dom free code
  intro num val cold U hu run B j inp γ lo hi p b Q piece onP y
  have s := (free num val cold U hu j inp).2
  have enc : Encoding run j B := code num val cold U hu j s
  have mem : run.spacing j ∈ spacings a := Set.mem_image_of_mem _ (s.1 j le_rfl).1
  have m := dom.margin _ (dom.extend mem)
  have pos : 0 < run.spacing j := by linarith only [m.gap,m.eta]
  obtain ⟨buf,⟨G⟩⟩ := mean_net enc lo hi piece onP pos m.eta lim.2
  obtain ⟨X,hX,e⟩ := piece
  change B.encode γ j p X = b at e
  have info := (enc γ lo hi p).2 X hX
  rw [e] at info
  obtain ⟨_,_,_,fixed,_,card,_,_,_,mean⟩ := info
  obtain ⟨sep,count,_⟩ := mean Q onP
  have ok := h _ (dom.extend mem) G buf (count.trans card.symm) sep fixed
  refine ⟨G,fun T hT m S valid phys I cut => ?_⟩
  obtain ⟨pairs,model⟩ := ok T hT m S valid phys I cut
  refine ⟨pairs,model _ _ (inp.1 j le_rfl).1 ?_⟩
  intro d hd le k x σ o ho
  exact (Root.plane_norm (inp.1 j le_rfl) d hd le k x σ o ho).trans
    (mul_le_mul_of_nonneg_right (budget_le val.2.2.2.2.2.2.2.2.2.2.1 j).2 (tree_nonneg none x o))

end Orient.Vib.Pinned

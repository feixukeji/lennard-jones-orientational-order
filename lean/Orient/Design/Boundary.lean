import Orient.Design.Basic

noncomputable section
open LJ LJ.Local MeasureTheory Set
open scoped Classical
namespace Orient.Concrete

-- (bits) the two possible outcomes, including a zero-probability outcome.
lemma bit_sum (r : Run) (p : Period) (X : Cloud) (x : Plane) (σ : Bits) (k : ℕ) :
    r.bit p X (x,insert k σ) k + r.bit p X (x,σ.erase k) k = 1 := by
  simp [Run.bit]

-- (2.9) extending the history never changes an earlier correction.
lemma history_agrees (a : Params) (U : Correction) {i j : ℕ} (h : i ≤ j) :
    history a U j i = trajectory a U i := by
  induction h with
  | refl => rfl
  | step hij ih =>
    rw [history,Function.update_of_ne (Nat.lt_succ_of_le hij).ne]
    exact ih

-- (2.11) the root used in the forward equation is the root of the final run.
lemma spacing_agrees (a : Params) (U : Correction) {i j : ℕ} (h : i ≤ j) :
    (frame a (history a U j)).spacing i = (run a U).spacing i := by
  change LJ.Exp.ell a.w.m a.w.n (root a (free a (history a U j i) i)) = _
  rw [history_agrees a U h]
  rfl

-- (2.8) every active bit uses its introduction spacing in a finite history.
lemma frozen (a : Params) (U : Correction) {k j : ℕ} (h : k ≤ a.topBit j)
    (p : Period) (X : Cloud) (x : Plane) :
    let r := frame a (history a U j)
    r.gate p X x k = (run a U).gate p X x k ∧
      r.contrasts p X x k = (run a U).contrasts p X x k := by
  have e : birth a k ≤ j := by
    unfold birth
    split
    · exact Nat.find_min' _ h
    exact Nat.zero_le _
  intro r
  change gate a r.spacing p X x k = gate a (run a U).spacing p X x k ∧
    contrasts a r.spacing p X x k = contrasts a (run a U).spacing p X x k
  have g : r.spacing (birth a k) = (run a U).spacing (birth a k) := spacing_agrees a U e
  rw [gate,gate,contrasts,contrasts,g]
  exact ⟨rfl,rfl⟩

-- (exit) the band has a label even in the degenerate R = 0 convention.
lemma no_labels (a : Params) (j : ℕ) : IsEmpty (labels a j ∅) := by
  refine ⟨fun f => ?_⟩
  have e : (((5*a.R j : ℕ):ℤ),0) ∈ band a j := by simp [band,rad]; omega
  obtain ⟨x,hx,_⟩ := f.property.2.1 _ e
  exact Finset.notMem_empty _ hx

lemma no_exit (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (z : Plane) :
    prelim a l j p z ∅ = 0 := by
  simp [prelim,total,keepBits]
  have e : IsEmpty (labels a j ((∅:Cloud) \ ∅)) := by simpa using no_labels a j
  exact (tsum_congr (fun f => (e.false f).elim : ∀ f : labels a j ((∅:Cloud) \ ∅),
    weight a l j p (z,∅,f) ∅ true = 0)).trans tsum_zero

-- (densityeq) exact normalization of the empty configuration.
theorem empty_weight {a : Params} {U : Correction} {j : ℕ} (p : Period)
    (h : (run a U).Input j) :
    (run a U).W j p ∅ = 1 ∧ ¬ (run a U).bad j p ∅ := by
  let r := run a U
  have e (i : ℕ) : r.exitRate i p ∅ = 0 := by
    have hp : ∀ z, r.prelim i p z ∅ = 0 := no_exit a r.spacing i p
    simp [Run.exitRate,hp]
  have : IsEmpty (p.central (points ∅)) := by
    refine ⟨fun x => ?_⟩
    have y := x.property.1
    simp [points] at y
  have energy : p.energy a.w.m a.w.n (points ∅) = 0 := by simp [Period.energy]
  have u : r.U j p ∅ = 0 := (h.1 j le_rfl).1.1 p
  have b : r.a = a := rfl
  change r.W _ _ _ = 1 ∧ ¬ r.bad _ _ _
  simp [Run.W,Run.bad,Run.chem,Run.smooth,Run.bits,hardFactor,e,u,b,energy]

-- (forward) the time endpoints are identities of corrections, including
-- uninstalled colours, small periods and the plane.
theorem endpoints_flow (a : Params) (U : Correction) (j : ℕ) :
    (run a U).flow j 0 = (run a U).U j ∧ (run a U).flow j 1 = (run a U).U (j+1) := by
  constructor
  · change advance (frame a (history a U j)) j 0 = history a U j j
    simp only [advance,↓reduceIte]
    rfl
  · change advance (frame a (history a U j)) j 1 = history a U (j+1) (j+1)
    rw [history,Function.update_self]

end Orient.Concrete

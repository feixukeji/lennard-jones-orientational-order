import Orient.Evo.Dyn.Spoke
import Orient.Evo.Dyn.StarMeas

noncomputable section
open LJ LJ.Local Set MeasureTheory
open scoped Classical ENNReal Fin.CommRing
namespace Orient.Evo.Dyn
open Concrete

variable {l τ : ℝ} {S : Set Plane} {x : Plane} {s : ℕ} {X Y : Patch}

def Lit (S : Set Plane) (l τ : ℝ) (x : Plane) (s : ℕ) (X : Patch) :=
  X ∈ placements S x s ∧ 0 < factor S l τ s X

lemma Lit.bright (a : Lit S l τ x s X) {v : Lattice} (hv : hex v ≤ 4*s) :
    Bright S l τ (X v) (fun k => X (v+eu k)) :=
  fun z => a.2.ne' (Finset.prod_eq_zero (Low.hex_le.mpr hv) z)

lemma Lit.spoke (a : Lit S l τ x s X) {v : Lattice} (hv : hex v ≤ 4*s) (i : Fin 6) :
    X (v+eu i) ∈ S ∧ X (v+eu i) ≠ X v := by
  have d : v+eu i ∈ ball (4*s+1) := Low.hex_le.mpr
    ((Low.hex_add _ _).trans (by rw [Low.hex_eu]; omega))
  refine ⟨a.1.2.2.1 d,fun e => Low.eu_ne i ?_⟩
  exact add_left_cancel ((a.1.2.1 d (Low.hex_le.mpr (by omega)) e).trans (add_zero _).symm)

lemma lit_unique (p : 0 < τ) (q : τ ≤ 1/100) (hl : 0 < l)
    (a : Lit S l τ x s X) (b : Lit S l τ x s Y)
    (h : X (1,0) = Y (1,0)) : X = Y := by
  have step (v : Lattice) (hv : hex v ≤ 4*s) (e : X v = Y v)
      (k : Fin 6) (hk : X (v+eu k) = Y (v+eu k)) :
      ∀ i, X (v+eu i) = Y (v+eu i) := by
    have t := a.bright hv
    rw [e] at t
    exact congrFun (t.unique p q hl (b.bright hv) (b.spoke hv) (k := k) hk)
  have d (n) (hn : n ≤ 4*s) (v : Lattice) (hv : hex v ≤ n) :
      X v = Y v ∧ ∀ i, X (v+eu i) = Y (v+eu i) := by
    induction n generalizing v with
    | zero =>
      have z := (Low.hex_zero v).mp (Nat.eq_zero_of_le_zero hv)
      subst v
      have e := a.1.1.trans b.1.1.symm
      exact ⟨e,step _ (hv.trans hn) e 0 (by rw [zero_add]; exact h)⟩
    | succ n ih =>
      rcases Nat.le_succ_iff.mp hv with t|t
      · exact ih (by omega) v t
      obtain ⟨w,k,rfl,hw⟩ := Low.descend t
      obtain ⟨z,hk⟩ := ih (by omega) w hw
      exact ⟨hk k,step _ (hv.trans hn) (hk k) (k+3)
        (by rw [Low.eu_rev,add_neg_cancel_right]; exact z)⟩
  funext v
  by_cases hv : v ∈ ball (4*s+1)
  · rcases Nat.le_succ_iff.mp (Low.hex_le.mp hv) with t|t
    · exact (d _ le_rfl _ t).1
    obtain ⟨w,k,rfl,hw⟩ := Low.descend t
    exact (d _ le_rfl w hw).2 k
  rw [a.1.2.2.2 v hv,b.1.2.2.2 v hv]

def first (Y : Patch) := toLex (Y (1,0) 0,Y (1,0) 1)
def chosen (S : Set Plane) (l τ : ℝ) (x : Plane) (s : ℕ) :=
  {Y ∈ placements S x s | 0 < factor S l τ s Y ∧
    ∀ W ∈ placements S x s, 0 < factor S l τ s W → first Y ≤ first W}

lemma choice_unique (p : 0 < τ) (q : τ ≤ 1/100) (hl : 0 < l)
    (a : X ∈ chosen S l τ x s) (b : Y ∈ chosen S l τ x s) : X = Y := by
  have d : first X = first Y := le_antisymm (a.2.2 Y b.1 b.2.1) (b.2.2 X a.1 a.2.1)
  have t := Prod.mk.inj (toLex.injective d)
  exact lit_unique p q hl ⟨a.1,a.2.1⟩ ⟨b.1,b.2.1⟩ (plane_ext t.1 t.2)

variable {α : Type} [MeasurableSpace α] {A : α → Set Plane} {u : α → Plane}

lemma first_le {X Y : α → Patch} (x : Measurable X) (y : Measurable Y) :
    MeasurableSet {a | first (X a) ≤ first (Y a)} := by
  simp only [first,Prod.Lex.toLex_le_toLex]
  have a (i : Fin 2) : Measurable fun u => X u (1,0) i := by fun_prop
  have b (i : Fin 2) : Measurable fun u => Y u (1,0) i := by fun_prop
  exact (measurableSet_lt (a 0) (b 0)).union
    ((measurableSet_eq_fun (a 0) (b 0)).inter (measurableSet_le (a 1) (b 1)))

lemma chosen_listed (m : Listed A) (z : Measurable u) (l τ : ℝ) (s : ℕ) :
    Listed fun a => chosen (A a) l τ (u a) s := by
  have b := placements_listed m z s
  constructor
  · intro y hy
    exact (b.item y hy).inter ((measurableSet_lt measurable_const (factor_meas m hy l τ s)).inter
      (b.all fun w hw => (measurableSet_lt measurable_const
        (factor_meas m hw l τ s)).imp (first_le hy hw)))
  obtain ⟨ι,c,f,g,d⟩ := b.cover
  exact ⟨ι,c,f,g,fun a _ h => d a h.1⟩

lemma chart_meas (m : Listed A) (z : Measurable u) (p : 0 < τ) (q : τ ≤ 1/100)
    (hl : 0 < l) (s : ℕ) : Measurable fun a => chart (A a) l τ (u a) s := by
  let B := fun a => chosen (A a) l τ (u a) s
  have b : Listed B := chosen_listed m z _ _ _
  intro D hD
  have e : (fun a => chart (A a) l τ (u a) s) ⁻¹' D =
      {a | ∃ Y ∈ B a, Y ∈ D} ∪ ({a | ∃ Y ∈ B a, True}ᶜ ∩ {_a | (0:Patch) ∈ D}) := by
    ext a
    rw [mem_preimage]
    by_cases h : ∃ Y, Y ∈ B a
    · have t : chart (A a) l τ (u a) s = h.choose := by
        unfold chart
        dsimp only
        exact dite_eq_left h
      rw [t]
      have w := h.choose_spec
      refine ⟨fun ha => Or.inl ⟨_,w,ha⟩,?_⟩
      rintro (⟨Y,hY,d⟩|d)
      · rwa [choice_unique p q hl w hY]
      exact (d.1 ⟨_,w,trivial⟩).elim
    have t : chart (A a) l τ (u a) s = 0 := by
      unfold chart
      dsimp only
      exact dite_eq_right h
    rw [t]
    simp [show ∀ Y, Y ∉ B a from not_exists.mp h]
  rw [e]
  exact (b.some (P := fun _ y => y ∈ D) (fun _ hy => hy hD)).union
    ((b.some (P := fun _ _ => True) (fun _ _ => MeasurableSet.univ)).compl.inter (fixed_pred _))

end Orient.Evo.Dyn

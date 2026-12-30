import Order.GasEnergy
import Order.SectorPartials
import Orient.Evo.Dyn.Stage
import Orient.Design.Taylor

/-! Fixed-period bounds for a correction from its mixed operations. -/
noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo.ActionEnergy
open Concrete SectorPartials SectorSpace

variable {r : Run} {j k : ℕ} {p : Period} {M : ℝ} {w : Cloud → ℝ}

-- Values off the valid sectors are unrestricted until the final masking.
structure Estimates (r : Run) (j : ℕ) (p : Period) (w : Cloud → ℝ) (M : ℝ) : Prop where
  value : ∀ X, r.sectorOK j p X → |w X| ≤ M
  jets : ∀ k (x : Sector k) (σ : Fin k → Bits), x ∈ domain r p k → coloured r j σ →
    ContDiffAt ℝ 7 (readSector p σ w) x ∧
    ∀ n : ℕ, n ≤ 7 → ‖iteratedFDeriv ℝ n (readSector p σ w) x‖ ≤ M

lemma Estimates.nonneg (h : Estimates r j p w M) : 0 ≤ M :=
  (abs_nonneg _).trans (h.value ∅ (by simp [Run.sectorOK,separated]))

lemma Estimates.mask (h : Estimates r j p w M) {B : ℝ} (le : M ≤ B) :
    sectorBound r j p (Dyn.masked r j p w) B := by
  constructor
  · intro X
    unfold Dyn.masked
    split
    next ok => exact (h.value X ok).trans le
    rw [abs_zero]
    exact h.nonneg.trans le
  intro n x σ hx hσ
  have e : readSector p σ (Dyn.masked r j p w) =ᶠ[𝓝 x] readSector p σ w := by
    filter_upwards [(domain_open r p n).mem_nhds hx] with y hy
    exact ite_eq_left (cloud_valid hy hσ)
  obtain ⟨sm,d⟩ := h.jets n x σ hx hσ
  refine ⟨sm.congr_of_eventuallyEq e,fun m hm => ?_⟩
  rw [(e.iteratedFDeriv ℝ m).eq_of_nhds]
  exact (d m hm).trans le

lemma data_of_words {n : ℕ} {f : Sector k → ℝ} {x : Sector k}
    (sm : ContDiffAt ℝ n f x)
    (b : ∀ l : List (Axis k), l.length ≤ n → |jet l f x| ≤ M) : Data M x n f := by
  induction n generalizing f with
  | zero => exact ⟨b [] le_rfl,sm.continuousAt⟩
  | succ n ih =>
    rw [Nat.cast_succ] at sm
    refine ⟨b [] (Nat.zero_le _),sm.continuousAt,fun a => ⟨?_,ih (part_smooth sm a.1 a.2) ?_⟩⟩
    · apply DifferentiableAt.comp _ _ (line_smooth _ _ _ _)
      rw [line_zero]
      exact sm.differentiableAt (by simp)
    exact fun l hl => b (a::l) (Nat.succ_le_succ hl)

private def cost (b : ℝ) (n : ℕ) := |b| * (Fintype.card (Fin n → Fin n) : ℝ)

lemma word_bound {V : Correction} {L b : ℝ} (hp : L ≤ p.L)
    (op : ∀ n : ℕ, 1 ≤ n → n ≤ 7 → opBound r.a.η L V n b false)
    {x : Sector k} (hx : x ∈ domain r p k) (σ : Fin k → Bits)
    (l : List (Axis k)) (lo : 1 ≤ l.length) (hi : l.length ≤ 7) :
    |jet l (readSector p σ (V p)) x| ≤ ∑ n ∈ Finset.Icc 1 7, cost b n := by
  change |jet l (fun y => sector p V σ y Finset.univ) x| ≤ _
  rw [jet_eq]
  let n := (ops l).length
  let o : Fin n → Op k := (ops l).get
  have hn : n ∈ Finset.Icc 1 7 := by simp [n,ops,lo,hi]
  have ok : allowed r.a.η p x o := by
    refine ⟨hx,fun i _ _ _ => ?_⟩
    have mem : o i ∈ ops l := List.get_mem _ _
    obtain ⟨a,_,eq⟩ := List.mem_map.mp mem
    rw [← eq]
    simp
  have u := op n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2 p hp k x σ o ok
  rw [show List.ofFn o = ops l from List.ofFn_get _] at u
  exact u.trans ((mul_le_mul (le_abs_self _) (count_trees p x o) (Gas.tree_nn p x o)
    (abs_nonneg _)).trans (Finset.single_le_sum (f := cost b)
      (fun i _ => by unfold cost; positivity) hn))

lemma correction (hη : 0 < r.a.η) (j : ℕ) {V : Correction} {L b : ℝ}
    (hp : L ≤ p.L) (reg : Regular r.a.η L V)
    (op : ∀ n : ℕ, 1 ≤ n → n ≤ 7 → opBound r.a.η L V n b false) :
    ∃ B, Estimates r j p (V p) B := by
  obtain ⟨N,hN,pack⟩ := card_bound p hη
  let B := max (N * |b|) (∑ n ∈ Finset.Icc 1 7, cost b n)
  have nn : 0 ≤ B := (show 0 ≤ N * |b| by positivity).trans (le_max_left _ _)
  have value (X) (ok : r.sectorOK j p X) : |V p X| ≤ B := by
    have d := fun a ha => (ok.2 a ha).1
    have v := correction_bound hp (op 1 le_rfl (by decide)) (reg.1 p) ok.1 d
    exact v.trans ((mul_le_mul_of_nonneg_left (le_abs_self b) (Nat.cast_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (pack X ok.1 d) (abs_nonneg _)).trans (le_max_left _ _)))
  have one : 1 ≤ (1+N*2)^7 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  refine ⟨(1+N*2)^7*B,fun X ok => (value X ok).trans (le_mul_of_one_le_left nn one),?_⟩
  intro k x σ hx hσ
  have data (y) (hy : y ∈ domain r p k) : Data B y 7 (readSector p σ (V p)) := by
    have sm : ContDiffAt ℝ (↑(7:ℕ)) (readSector p σ (V p)) y :=
      reg.2.2 p (by rintro _ e; cases e; exact hp) k y σ hy
    refine data_of_words sm fun l hl => ?_
    rcases Nat.eq_zero_or_pos l.length with e|pos
    · rw [List.length_eq_zero_iff.mp e]
      exact value _ (cloud_valid hy hσ)
    exact (word_bound hp op hy σ l pos hl).trans (le_max_right _ _)
  have hs := domain_open r p k
  obtain ⟨sm,bd⟩ := to_bound hs nn data
  refine ⟨sm.contDiffAt (hs.mem_nhds hx),fun m hm => (bd x hx m hm).trans ?_⟩
  have ok := cloud_valid hx hσ
  have le := pack _ ok.1 (fun a ha => (ok.2 a ha).1)
  rw [cloud_card hη hx] at le
  gcongr

end Orient.Evo.ActionEnergy

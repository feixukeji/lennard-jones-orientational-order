import Orient.Design.Closure
import Orient.Design.Walls
import Orient.Vib.Branch

/-! Applying the branch bound to the zero-bit restrictions of all earlier
corrections. The argument requires neither `Spaced` nor advance to j+1. -/
noncomputable section
open LJ LJ.Exp Filter Topology Set Orient.Concrete
open scoped Classical
namespace Orient.Vib

def blank (X : Cloud) : Cloud := X.image fun a => (a.1,∅)
def forget (U : Correction) : Correction := fun p X => U p (blank X)

lemma sector_forget {k : ℕ} (p : Option Period) (U : Correction) (σ : Fin k → Bits) :
    sector p (forget U) σ = sector p U (fun _ => ∅ : Fin k → Bits) := by
  funext x S
  rw [sector,forget,blank,Finset.image_image]; rfl

lemma sep_blank {η : ℝ} {X : Cloud} (h : separated none η X) :
    separated none η (blank X) := by
  intro a ha b hb hn
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  exact h i hi j hj (by rintro rfl; contradiction)

lemma small_forget {U : Correction} {η L b B : ℝ} (h : small η L b U)
    (le : b ≤ B) : small η L B (forget U) := by
  obtain ⟨⟨empty,symm,reg⟩,vol,op⟩ := h
  refine ⟨⟨fun p => by simp [forget,blank,empty],?_,?_⟩,?_,?_⟩
  · intro X sep f
    have e := symm _ (sep_blank sep) f
    simp only [forget,blank,Finset.image_image] at e ⊢
    exact e
  · intro p hp k x σ hs
    simp only [sector_forget]
    exact reg p hp k x (fun _ => ∅) hs
  · intro p hp z t ht k x σ o hx hs
    rw [sector_forget,sector_forget]
    exact (vol p hp z t ht k x (fun _ => ∅) o hx hs).trans
      (div_le_div_of_nonneg_right le (by positivity))
  · intro n hn hn' p hp k x σ o ho
    rw [sector_forget]
    exact (op n hn hn' p hp k x (fun _ => ∅) o ho).trans
      (mul_le_mul_of_nonneg_right le (tree_nonneg p x o))

variable {r : Run} {j : ℕ}

lemma zero_input (v : r.a.Valid) (h : r.Input j) (i : ℕ) (hi : i ≤ j) :
    ReferenceInput r (r.zeroBit i) := by
  have n := v.2.2.2.2.2.2.2.2.2.2.1
  have w := small_forget (h.1 i hi) (budget_le n i).2
  let L := r.a.minL i
  refine ⟨⟨max 1 L,lt_max_of_lt_left one_pos,⟨w.1.1,w.1.2.1,?_⟩,?_,?_⟩,?_⟩
  · intro p hp
    exact w.1.2.2 p fun a ha => (le_max_right _ _).trans (hp a ha)
  · intro p hp
    exact w.2.1 p ((le_max_right _ _).trans hp)
  · intro k hk hk' p hp
    apply w.2.2 k hk hk' p
    cases p with
    | none => exact hp
    | some p => exact (le_max_right _ _).trans hp
  · intro p X
    rw [Run.zeroBit,Run.zeroBit,Finset.image_image]
    rfl

lemma reference_norm {U : Correction} (h : ReferenceInput r U) :
    PlaneNorm r.a.η U r.a.normBudget := by
  obtain ⟨⟨_,_,_,_,b⟩,_⟩ := h
  exact fun n hn hn' => b n hn (by omega) none (decide_eq_true hn')

lemma zero_drift (h : r.Input j) (i : ℕ) (hi : i < j) :
    PlaneNorm r.a.η (r.zeroBit (i+1)-r.zeroBit i) (r.a.drift i) := by
  change PlaneNorm _ (forget (r.U (i+1)-r.U i)) _
  intro k hk hk' m x σ o ho
  rw [sector_forget]
  exact h.2 i hi k hk hk' none rfl m x (fun _ => ∅) o ho

lemma F_eq (r : Run) (i : ℕ) :
    r.F i = branch r (r.zeroBit i) (r.a.topBit i) := rfl

def History (r : Run) (j : ℕ) :=
  (∀ i ≤ j, SmoothOn (r.F i) (spacings r.a) r.a.Fbudget) ∧
  ∀ i < j, ∀ x ∈ spacings r.a,
    distance (r.F (i+1)) (r.F i) x ≤
      r.a.Fbudget*(r.a.drift i+Real.exp (-r.a.c*r.a.β*r.a.scale i))

theorem history_bound (v : r.a.Valid) (cold : r.a.Cold) (h : r.Input j)
    (s : Stability r) : History r j := by
  have b : 0 ≤ r.a.Fbudget := by
    have hp := Gen.spacing_pos (by linarith [r.a.w.hn] : 2 < r.a.w.n) r.a.w.hm
    unfold Params.Fbudget; positivity
  have hb := v.2.2.2.2.2.2.2.2.2.2.2.2.1
  have u (i) (hi : i ≤ j) := s _ (zero_input v h i hi) (r.a.topBit i)
  constructor
  · intro i hi
    exact ⟨fun x hx => (u i hi x hx).1,fun x hx => (u i hi x hx).2.1,
      fun x hx => (u i hi x hx).2.2.1⟩
  intro i hi x hx
  have z := (u (i+1) hi x hx).2.2.2 _ (zero_input v h i hi.le) (r.a.topBit i)
    _ (show 0 ≤ r.a.drift i from (Real.exp_pos _).le) (zero_drift h i hi)
  refine z.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) b)
  split
  · exact (Real.exp_pos _).le
  rw [min_eq_right (top_mono hb i)]
  apply Real.exp_le_exp.mpr
  have hd := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cold.2.2.1.le) cold.1.le
  apply mul_le_mul_of_nonpos_left _ hd
  simp only [Params.scale,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  linarith [show 0 ≤ (2:ℝ)^r.a.topBit i by positivity]

lemma ref_mem (a : Params) (U : Correction) (v : a.Valid) (j : ℕ) :
    (D.run a U).spacing j ∈ spacings a := by
  refine mem_image_of_mem _ (show root a (free a ((D.run a U).U j) j) ∈ Icc a.tlo a.thi from ?_)
  unfold root
  split
  · rename_i h; exact h.choose_spec.1
  exact ⟨v.2.2.2.2.1.le,v.2.2.2.2.2.1.le⟩

theorem history_mass (a : TorusControl r (spacings r.a)) (v : r.a.Valid)
    (h : r.Input j) (x : ℝ) (hx : x ∈ spacings r.a) :
    Tendsto (r.massLog j x) atTop (𝓝 (r.F j x-r.site (r.zeroBit j) x)) := by
  rw [Run.F,add_sub_cancel_left]
  exact mass_limit (a.eventually (zero_input v h j le_rfl) (r.a.topBit j) hx)

end Orient.Vib

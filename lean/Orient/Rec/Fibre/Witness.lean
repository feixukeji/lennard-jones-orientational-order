import Orient.Rec.Fibre.Relative

/-! Extract the large physical contrast and its signed coordinate, including
the installed-bit case where only half of the threshold is guaranteed. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j k : ℕ} {p : Period} {X : Cloud} {x : Plane}

def observed (r : Run) (j : ℕ) (p : Period) (X : Cloud) (x : Plane) (k : ℕ) : Patch :=
  chart (support p X) (spacingAt r j k) r.a.τ x (2^k)

def level (r : Run) (j k : ℕ) := if k ≤ r.a.topBit j then r.a.b/2 else r.a.b

lemma chart_pos_mem {l τ : ℝ} {S : Set Plane} {s : ℕ} (hl : 0 < l) (ht : 0 < τ) (hs : τ ≤ 1/1000)
    (h : 0 < factor S l τ s (chart S l τ x s)) : chart S l τ x s ∈ placements S x s := by
  unfold chart at h ⊢
  dsimp only at h ⊢
  split
  next e => exact e.choose_spec.1
  next e =>
    rw [dite_eq_right e] at h
    have a := star_ne (S := S) (x := 0) (f := fun _ => 0) hl ht hs
      (fun t => h.ne' (Finset.prod_eq_zero (zero_mem (4*s)) t))
    have u := a.1.length 0
    rw [sub_self,norm_zero,zero_sub,abs_neg,abs_of_pos hl] at u
    linarith

lemma installed_contrast (hx : r.admissible j p X) {u : Plane × Bits} (hu : u ∈ X)
    (hk : k ≤ r.a.topBit j) (a : k ∈ u.2) :
    r.gate p X u.1 k ≠ 0 ∧ ∃ z ∈ r.args p X u.1 k, 1/2 < z := by
  have t : r.bit p X u k ≠ 0 := by
    intro z
    have e : r.bits j p X X = 0 := Finset.prod_eq_zero hu <|
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) z
    exact hx.2.2.1.ne' (by rw [Run.W,e,mul_zero])
  rw [Run.bit,ite_eq_left a] at t
  obtain ⟨g,d⟩ := mul_ne_zero_iff.mp t
  refine ⟨g,?_⟩
  by_contra! bad
  have e : (r.args p X u.1 k).map wallWeight = (r.args p X u.1 k).map fun _ => (1:ℝ) := by
    apply List.map_inj_left.mpr
    intro z hz
    simp [wallWeight,show wall z = 0 by rw [wall,ite_eq_left (bad z hz)]]
  apply d
  rw [Run.survival,e]
  simp

lemma selected_data (R : Ready r j) (hx : r.admissible j p X) (m : (x,k) ∈ selections r j p X) :
    let P := observed r j p X x k
    P ∈ placements (support p X) x (2^k) ∧ 0 < factor (support p X) (spacingAt r j k) r.a.τ (2^k) P ∧
    (∃ t ∈ lengths P 0 k, level r j k < Real.sqrt (2^k)*t) ∧ 100*2^k ≤ r.a.M j := by
  intro P
  have d := R.frozen hx k
  by_cases b : k ≤ r.a.topBit j
  · obtain ⟨u,hu,rfl,h⟩ := selected_mem m
    obtain ⟨g,t,a,e⟩ := installed_contrast hx hu b (h b)
    rw [R.eqG,gate] at g
    rw [Run.args,R.eqC,contrasts] at a
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp a
    have eq : spacingAt r j k = r.spacing (birth r.a k) := ite_eq_left b
    have gp : 0 < gateOn (support p X) (spacingAt r j k) r.a.τ u.1 (2^k) := by
      rw [eq]
      exact lt_of_le_of_ne (le_min zero_le_one (le_max_left _ _)) (Ne.symm g)
    obtain ⟨ma,fa⟩ := chart_of_gate d.positive d.tau d.small gp
    refine ⟨ma,fa,⟨v,by unfold P observed; rw [eq]; exact mv,?_⟩,?_⟩
    · rw [level,ite_eq_left b]
      linarith [(lt_div_iff₀ R.valid.2.2.2.2.2.2.2.1).mp e]
    have hp : r.a.R j ≠ 0 := by
      intro z
      have he := hx.1
      simp [Run.reference,Params.M,z] at he
      exact p.pos.ne' he
    have l : (1:ℝ) ≤ r.a.R j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
    have u := Real.rpow_le_rpow_of_exponent_le l (by norm_num : (3/4:ℝ) ≤ 1)
    rw [Real.rpow_one] at u
    have le : r.a.topBit j ≤ Nat.log 2 (r.a.R j) :=
      Nat.log_mono_right (by simpa using Nat.floor_mono u)
    exact Nat.mul_le_mul_left 100 ((Nat.pow_le_pow_right (by decide) (b.trans le)).trans
      (Nat.pow_log_le_self _ hp))
  obtain ⟨i,_,mi⟩ := Finset.mem_biUnion.mp m
  obtain ⟨u,mu,eu⟩ := Finset.mem_image.mp mi
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eu
  have a := (Finset.mem_filter.mp (Finset.mem_filter.mp mu).1).2
  rw [ite_eq_right b] at a
  have eq : spacingAt r j i = r.spacing j := ite_eq_right b
  have f : 0 < factor (support p X) (spacingAt r j i) r.a.τ (2^i) P := by
    unfold P observed; rw [eq]; exact a.2.1
  refine ⟨chart_pos_mem d.positive d.tau d.small f,f,?_,a.1⟩
  unfold P observed level
  rw [eq,ite_eq_right b]
  exact a.2.2.2

lemma find_spec {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] (a : α)
    (h : ∃ x ∈ l, P x) :
    let x := (l[l.findIdx (fun x => decide (P x))]?).getD a
    x ∈ l ∧ P x := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    by_cases e : P x
    · simp [List.findIdx_cons,e]
    have b := ih (by simpa [e] using h)
    simp only [List.findIdx_cons,decide_eq_true_eq,e,↓reduceIte,List.getElem?_cons_succ]
    exact ⟨.tail _ b.1,b.2⟩

def axis (d : ℕ) (G : Plane × Plane) := [G.1 0,G.1 1,G.2 0,G.2 1][d]?.getD 0
def project (d : ℕ) (s : Bool) (G : Plane × Plane) := if s then axis d G else -axis d G

lemma max_entry (G : Plane × Plane) :
    ∃ t ∈ [G.1 0,G.1 1,G.2 0,G.2 1], frob G ≤ 2*|t| := by
  by_contra! h
  have e (w) (m : w ∈ [G.1 0,G.1 1,G.2 0,G.2 1]) : 4*w^2 < ‖G.1‖^2+‖G.2‖^2 := by
    have u := pow_lt_pow_left₀ (h _ m) (by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow,sq_abs,frob,Real.sq_sqrt (by positivity)] at u
    linarith
  linarith [e (G.1 0) (by simp),e (G.1 1) (by simp),e (G.2 0) (by simp),e (G.2 1) (by simp),
    norm_sq_coord G.1,norm_sq_coord G.2]

abbrev Evidence := ℕ × ℕ × ℕ × Bool

def testAt (k : ℕ) (a : Evidence) := ((tests (2^k))[a.2.1]?).getD 0
def reading (k : ℕ) (a : Evidence) (P : Patch) :=
  Real.sqrt (2^k) * project a.2.2.1 a.2.2.2 (testAt k a P)

lemma large_reading (R : Ready r j) (hx : r.admissible j p X) (m : (x,k) ∈ selections r j p X) :
    let a := witness r j p X x k
    testAt k a ∈ tests (2^k) ∧ r.a.b/4 ≤ reading k a (observed r j p X x k) := by
  let P := observed r j p X x k
  let t := level r j k
  let i := (tests (2^k)).findIdx fun f => decide (t < Real.sqrt (2^k)*frob (f P))
  let f := ((tests (2^k))[i]?).getD 0
  let G := f P
  let D := [G.1 0,G.1 1,G.2 0,G.2 1]
  let d := D.findIdx fun t => decide (frob G ≤ 2*|t|)
  have a : ∃ g ∈ tests (2^k), t < Real.sqrt (2^k)*frob (g P) := by
    obtain ⟨v,hv,ev⟩ := (selected_data R hx m).2.2.1
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hv
    exact ⟨g,hg,by simpa only [zero_add] using ev⟩
  have u : f ∈ tests (2^k) ∧ t < Real.sqrt (2^k)*frob G := find_spec _ _ 0 a
  have v : frob G ≤ 2*|axis d G| := (find_spec D _ 0 (max_entry G)).2
  have e : project d (decide (0 < axis d G)) G = |axis d G| := by
    unfold project
    by_cases h : 0 < axis d G
    · simp [h,abs_of_pos h]
    simp [h,abs_of_nonpos (le_of_not_gt h)]
  have b : r.a.b/2 ≤ t := by unfold t level; split <;> linarith [R.valid.2.2.2.2.2.2.2.1]
  have eq : Real.sqrt ((2^k:ℕ):ℝ) = Real.sqrt (2^k) := by push_cast; rfl
  intro a'
  unfold a' witness
  dsimp only
  rw [eq]
  refine ⟨u.1,?_⟩
  change r.a.b/4 ≤ Real.sqrt (2^k)*project d (decide (0 < axis d G)) G
  rw [e]
  linarith [mul_le_mul_of_nonneg_left v (Real.sqrt_nonneg (2^k))]

end Orient.Rec.Fibre

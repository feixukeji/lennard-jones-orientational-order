import Orient.Evo.History
import Orient.Evo.Value
import Orient.Design.Walls

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Evo
open Concrete

lemma keep_eq {X : Cloud} {k : ℕ} (h : ∀ x ∈ X, ∀ i ∈ x.2, i ≤ k) :
    keepBits k X = X := by
  unfold keepBits
  refine Eq.trans (Finset.image_congr ?_) (Finset.image_id (s := X))
  exact fun x hx => Prod.ext rfl (Finset.filter_eq_self.mpr (h x hx))

lemma keep_sector {k m : ℕ} (x : Fin k → Plane) (p : Option Period) (σ : Fin k → Bits)
    (A : Finset (Fin k)) :
    keepBits m (A.image fun i => (rep p (x i),σ i)) =
      A.image fun i => (rep p (x i),(σ i).filter (· ≤ m)) := by
  rw [keepBits,Finset.image_image]; rfl

lemma solves_advance {r : Run} {j : ℕ} (hc : ∀ p, Central r j p)
    (ex : ∃ V, solves r j V) : solves r j (advance r j) := by
  let V := ex.choose
  have v : solves r j V := ex.choose_spec
  have z : advance r j 0 = r.U j := by simp [advance]
  refine ⟨z,fun p hp => ?_⟩
  have eq (t : ℝ) (X) (hx : ∀ x ∈ X, ∀ i ∈ x.2, i ≤ r.a.topBit j) :
      advance r j t p X = V t p X := by
    by_cases ht : t = 0
    · rw [ht,z,v.1]
    simp only [advance,ht,ex,↓reduceDIte,↓reduceIte,hp,keep_eq hx,V]
  obtain ⟨⟨C,b⟩,s,d⟩ := v.2 p hp
  refine ⟨⟨C,fun t ht X hx => ?_⟩,?_,?_⟩
  · rw [eq t X (fun x h => (hx.2 x h).2)]
    exact b t ht X hx
  · intro t ht k x σ hs hk
    have e (y : Fin k → Plane) : sector p (advance r j t) σ y Finset.univ =
        sector p (V t) σ y Finset.univ := by
      apply eq
      intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact hk i
    simp only [e]
    exact s t ht k x σ hs hk
  intro t ht X hx
  have g (u : ℝ) (Y) (hy : r.sectorOK j p Y) := eq u Y (fun x h => (hy.2 x h).2)
  simp only [g _ X hx,incoming_eq (hc p) hx (g t)]
  exact d t ht X hx

variable {a : Params} {U : Correction} {j : ℕ}

theorem flow_solves (ex : ∃ V, solves (run a U) j V) :
    solves (run a U) j ((run a U).flow j) := by
  apply (solves_agrees a U j _).mp
  exact solves_advance (fun p _ _ h => h.1)
    ⟨ex.choose,(solves_agrees a U j _).mpr ex.choose_spec⟩

theorem flow_sector (ha : Numeric a) (cold : a.Cold) (hi : (run a U).Inflow j)
    (ex : ∃ V, solves (run a U) j V) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {p : Period} (hp : a.radius j ≤ p.L) {X : Cloud} (hx : (run a U).sectorOK j p X) :
    let r := run a U
    (r.flow j t p X - r.U j p X) ∈ Icc 0 (a.C*a.δ j*p.area/(a.R j : ℝ)^2) ∧
    HasDerivWithinAt (fun u => r.flow j u p X) (rate r j p X t (r.flow j t)) (Icc 0 1) t := by
  intro r
  have sol := flow_solves ex
  have h := value_bound cold (central a U j p) hi sol hp hx ht
  refine ⟨⟨h.1,h.2.trans ?_⟩,(sol.2 p hp).2.2 t ht X hx⟩
  have b : 0 ≤ intensity r j p := intensity_nonneg cold
  refine (mul_le_of_le_one_right b ht.2).trans ((le_mul_of_one_le_left b ha.big).trans_eq ?_)
  change a.C * (a.δ j * p.area / (a.R j:ℝ)^2) = _
  rw [← mul_div_assoc,← mul_assoc]

lemma flow_cut (hu : a.Thin U) (hb : 1 < a.B) (j : ℕ) (t : ℝ) (p : Period) (X : Cloud) :
    (run a U).flow j t p X = (run a U).flow j t p (keepBits (a.topBit j) X) := by
  by_cases ht : t = 0
  · rw [ht,(endpoints_flow a U j).1]
    exact old_U hu hb j p X
  change advance (past a U j) j t p X = advance (past a U j) j t p _
  simp only [advance,ht,↓reduceIte,show (past a U j).a = a from rfl,trim le_rfl]

lemma torus_smooth (hu : a.Thin U) (hb : 1 < a.B) (ex : ∃ V, solves (run a U) j V)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {p : Period} (hp : a.radius j ≤ p.L)
    {k : ℕ} (x : Fin k → Plane) (σ : Fin k → Bits)
    (hs : ∀ i l, i ≠ l → a.η < sepDist p (x i) (x l)) :
    ContDiffAt ℝ 7 (fun y => sector p ((run a U).flow j t) σ y Finset.univ) x := by
  let τ := fun i => (σ i).filter (· ≤ a.topBit j)
  have eq (y : Fin k → Plane) : sector p ((run a U).flow j t) σ y Finset.univ =
      sector p ((run a U).flow j t) τ y Finset.univ := by
    unfold sector
    rw [flow_cut hu hb j,keep_sector]
  simp only [eq]
  exact ((flow_solves ex).2 p hp).2.1 t ht k x τ hs fun _ _ h => (Finset.mem_filter.mp h).2

end Orient.Evo

import Orient.Evo.Low.Support

noncomputable section
open LJ LJ.Local Set Filter
open scoped Classical ENNReal
namespace Orient.Evo.Low
open Concrete

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud}

lemma exit_zero (a : Params) (U : Correction) {i : ℕ}
    (zero : ∀ x ∈ X, x.2 = ∅)
    (h : ∀ x ∈ X, trigger a ((run a U).spacing i) i (Concrete.support p X) x = 0) :
    (run a U).exitRate i p X = 0 := by
  let l := (run a U).spacing
  have e : keepBits (a.topBit i) X = X := by
    unfold keepBits
    apply Eq.trans _ (Finset.image_id (s := X))
    exact Finset.image_congr fun x hx => Prod.ext rfl
      (show x.2.filter (· ≤ a.topBit i) = x.2 by simp [zero _ hx])
  have q (z : Plane) : prelim a l i p z X = 0 := by
    rw [prelim,e,total]
    apply Finset.sum_eq_zero
    intro A hA
    have eq : X \ A ∪ A = X := Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hA)
    have d (f : labels a i (X \ A)) : detect a i (l i) p (z,X \ A,f) (X \ A ∪ A) = 0 := by
      rw [eq]
      unfold detect
      dsimp only
      rw [Finset.prod_eq_one (fun x hx => ?_),sub_self,mul_zero]
      simp [l,h x hx]
    simp only [weight,↓reduceIte,d,mul_zero,tsum_zero,max_self]
  have z (x : Plane) : (run a U).prelim i p x X = 0 := q x
  simp [Run.exitRate,z]

lemma wall_exp (L : List ℝ) (h : (L.map wall).sum ≠ ⊤) :
    (L.map wallWeight).prod = Real.exp (-(L.map wall).sum.toReal) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons,List.sum_cons] at h
    obtain ⟨a,b⟩ := ENNReal.add_ne_top.mp h
    rw [List.map_cons,List.prod_cons,ih b,List.map_cons,List.sum_cons,ENNReal.toReal_add a b,
      neg_add,Real.exp_add,wallWeight,ite_eq_right a]

def Rows (r : Run) (j : ℕ) (u : Field (r.a.M j)) (i : Index r j) (k : ℕ) :=
  scaled r.a (periodic u i) 0 k

def cost (r : Run) (j : ℕ) (u : Field (r.a.M j)) :=
  ∑ i, ∑ k ∈ Finset.range (r.a.topBit j+1), ((Rows r j u i k).map wall).sum

lemma bits_lower {u : Field (r.a.M j)} (fin : cost r j u ≠ ⊤) (g : Gates r j)
    (hp : r.a.minL j ≤ p.L) {y : Field (r.a.M j)}
    (sep : separated p r.a.η (physical p y)) (card : (physical p y).card = r.a.M j ^ 2)
    (perm : ∀ i k, k ≤ r.a.topBit j → r.gate p (physical p y) (p.wrap (y i)) k ≠ 0 →
      (r.args p (physical p y) (p.wrap (y i)) k).Perm (Rows r j u i k)) :
    Real.exp (-(cost r j u).toReal) ≤ r.bits j p (physical p y) (physical p y) := by
  let X := physical p y
  let F := fun i => (p.wrap (y i),(∅:Bits))
  have ok : r.sectorOK j p X := by
    refine ⟨sep,fun x hx => ?_⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(p.wrap_spec _).1,by simp⟩
  have inj : InjOn F ↑(Finset.univ : Finset (Index r j)) := by
    apply Finset.card_image_iff.mp
    simpa [Index,pow_two,F,physical] using card
  have f (i : Index r j) (_ : i ∈ Finset.univ) :
      (∑ k ∈ Finset.range (r.a.topBit j+1), ((Rows r j u i k).map wall).sum) ≠ ⊤ :=
    fun h => fin (ENNReal.sum_eq_top.mpr ⟨i,Finset.mem_univ _,h⟩)
  rw [cost,ENNReal.toReal_sum f,← Finset.sum_neg_distrib,Real.exp_sum,Run.bits,
    show physical p y = Finset.univ.image F from rfl,Finset.prod_image inj]
  refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i hi => ?_
  have t (k) (hk : k ∈ Finset.range (r.a.topBit j+1)) :
      ((Rows r j u i k).map wall).sum ≠ ⊤ :=
    fun h => f i hi (ENNReal.sum_eq_top.mpr ⟨k,hk,h⟩)
  rw [ENNReal.toReal_sum t,← Finset.sum_neg_distrib,Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun k hk => ?_
  have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  obtain ⟨a,b,_⟩ := (g p hp _ ok).2.2.1 (F i) (Finset.mem_image_of_mem F hi) k h
  change _ ≤ r.bit p X (F i) k
  rw [Run.bit,ite_eq_right (show k ∉ (F i).2 by simp [F])]
  by_cases z : r.gate p X (F i).1 k = 0
  · rw [z,zero_mul,sub_zero]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  have e : r.survival p X (F i).1 k = Real.exp (-((Rows r j u i k).map wall).sum.toReal) :=
    ((perm i k h z).map wallWeight).prod_eq.trans (wall_exp _ (t k hk))
  rw [← e]
  linarith [mul_nonneg (sub_nonneg.mpr a.2) (sub_nonneg.mpr b.2)]

def SmoothBound (r : Run) (j : ℕ) (p : Period) (X : Cloud) (u : Field (r.a.M j)) :=
  (r.a.M j:ℝ)^2 * (-r.a.β*LJ.Exp.eT r.a.w.m r.a.w.n (r.tRef j) +
    r.site (r.zeroBit j) (r.spacing j)) -
    smoothEnergy r.a (r.zeroBit j) (r.spacing j) u - 1 ≤ r.smooth j p X

lemma compare {u : Field (r.a.M j)} {y : Field (r.a.M j)}
    (g : Gates r j) (hp : r.a.minL j ≤ p.L) (sep : separated p r.a.η (physical p y))
    (hard : hardFactor r.a.η p (physical p y) = 1) (card : (physical p y).card = r.a.M j ^ 2)
    (fin : r.complete j (r.spacing j) (r.a.M j) u ≠ ⊤)
    (en : r.complete j (r.spacing j) (r.a.M j) u =
      ENNReal.ofReal (smoothEnergy r.a (r.zeroBit j) (r.spacing j) u) + cost r j u)
    (exit : ∀ i < j, r.exitRate i p (physical p y) = 0)
    (perm : ∀ i k, k ≤ r.a.topBit j → r.gate p (physical p y) (p.wrap (y i)) k ≠ 0 →
      (r.args p (physical p y) (p.wrap (y i)) k).Perm (Rows r j u i k))
    (sm : SmoothBound r j p (physical p y) u) :
    Real.exp (crystalLog r j u - 1) ≤ r.W j p (physical p y) := by
  rw [en] at fin
  have t := (ENNReal.add_ne_top.mp fin).2
  rw [Run.W,hard,mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bits_lower t g hp sep card perm)
    (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp,crystalLog,en,ENNReal.toReal_add ENNReal.ofReal_ne_top t,
    Run.chem,Finset.sum_eq_zero (fun i hi => exit i (Finset.mem_range.mp hi)),card,Nat.cast_pow,
    ENNReal.toReal_ofReal']
  unfold SmoothBound at sm
  linarith [le_max_left (smoothEnergy r.a (r.zeroBit j) (r.spacing j) u) 0]

end Orient.Evo.Low

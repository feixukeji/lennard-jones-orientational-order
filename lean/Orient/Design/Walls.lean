import Orient.Design.Basic

noncomputable section
open Set LJ LJ.Local LJ.Exp
open scoped Classical
namespace Orient.Concrete

lemma trim {k l : ℕ} (h : k ≤ l) (X : Cloud) :
    keepBits k (keepBits l X) = keepBits k X := by
  unfold keepBits
  rw [Finset.image_image]
  refine Finset.image_congr (fun x hx => ?_)
  simp only [Function.comp_apply,Prod.mk.injEq,true_and]
  ext i
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun e => ⟨⟨e.1,e.2.trans h⟩,e.2⟩⟩

lemma erase_bits (k : ℕ) (X : Cloud) :
    (keepBits k X).image (fun x => (x.1,(∅:Bits))) = X.image (fun x => (x.1,(∅:Bits))) := by
  rw [keepBits,Finset.image_image]
  rfl

lemma top_mono {a : Params} (hb : 1 < a.B) (i : ℕ) : a.topBit i ≤ a.topBit (i+1) := by
  apply Nat.log_mono_right
  apply Nat.floor_mono
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact_mod_cast (show a.R i ≤ a.R (i+1) from Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega : 0 < a.B) (Nat.le_succ i)))

lemma old_U {a : Params} {U : Correction} (hu : a.Thin U) (hb : 1 < a.B)
    (i : ℕ) (p : Period) (X : Cloud) :
    trajectory a U i p X = trajectory a U i p (keepBits (a.topBit i) X) := by
  cases i with
  | zero =>
    change U p X = U p (keepBits _ X)
    rw [hu.2.1 p X,hu.2.1 p (keepBits _ X),erase_bits]
  | succ i =>
    simp only [trajectory,history,Function.update_self,advance,one_ne_zero,↓reduceIte,
      show (frame a (history a U i)).a = a from rfl,trim (top_mono hb i)]

lemma normal (a : Params) (l : ℕ → ℝ) (j : ℕ) (p : Period) (z : Plane) (X : Cloud)
    (h : ∀ x ∈ X, ∀ k ∈ x.2, k ≤ a.topBit j) :
    0 ≤ prelim a l j p z X ∧
    ∑ A ∈ X.powerset, (∑' f : labels a j (X \ A), old a l j p (z,X \ A,f) A) =
      prelim a l j p z X / (1 + prelim a l j p z X) := by
  have e : keepBits (a.topBit j) X = X := by
    calc
      _ = X.image id := Finset.image_congr fun x hx => by
        simp only [id,Finset.filter_eq_self.mpr (h x hx)]
      _ = _ := Finset.image_id
  have eq : prelim a l j p z X = total a l j p z X := by rw [prelim,e]
  constructor
  · rw [eq]
    exact Finset.sum_nonneg fun A _ => tsum_nonneg fun f => le_max_left _ _
  conv_rhs => lhs; rw [eq,total]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun A hA => ?_
  simp only [old,Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hA),tsum_div_const]

lemma wall_unit (z : ℝ) : wallWeight z ∈ Icc (0:ℝ) 1 := by
  unfold wallWeight
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩

lemma survive (l : List ℝ) : (l.map wallWeight).prod ∈ Icc (0:ℝ) 1 := by
  induction l with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons z l ih =>
    rw [List.map_cons,List.prod_cons]
    exact ⟨mul_nonneg (wall_unit z).1 ih.1,
      (mul_le_of_le_one_left ih.1 (wall_unit z).2).trans ih.2⟩

lemma surely {r : Run} {p : Period} {X : Cloud} {x : Plane × Bits} {k : ℕ}
    (hg : r.gate p X x.1 k = 1) (hk : k ∉ x.2) :
    r.bit p X x k = r.survival p X x.1 k := by
  simp only [Run.bit,hk,↓reduceIte,hg,one_mul,sub_sub_cancel]

lemma strict {r : Run} {j : ℕ} {p : Period} {X : Cloud} {x : Plane × Bits} {k : ℕ}
    (hx : x ∈ X) (h : k ≤ r.a.topBit j) (hg : r.gate p X x.1 k = 1) (hk : k ∉ x.2)
    (hw : 0 < r.W j p X) (z : ℝ) (hz : z ∈ r.args p X x.1 k) : z < 1 := by
  by_contra! e
  have w : wallWeight z = 0 := by
    have a : ¬ z ≤ 1/2 := by linarith
    have t : wall z = ⊤ := by rw [wall]; split_ifs <;> first | rfl | linarith
    simp [wallWeight,t]
  have b : r.bit p X x k = 0 := by
    rw [surely hg hk]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨z,hz,w⟩)
  have f : r.bits j p X X = 0 := Finset.prod_eq_zero hx <|
    Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le h)) b
  simp [Run.W,f] at hw

lemma gates {a : Params} {U : Correction} (v : a.Valid) (hu : a.Thin U)
    (j : ℕ) : Gates (run a U) j := by
  let r := run a U
  let l := r.spacing
  have hb := v.2.2.2.2.2.2.2.1
  have hB := v.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro p _ X ok
  refine ⟨fun i _ => ⟨old_U hu hB i p X,?_⟩,?_,?_,?_⟩
  · have eq : ∀ z, r.prelim i p z X = r.prelim i p z (keepBits (a.topBit i) X) := by
      intro z
      change total a l i p z _ = total a l i p z (keepBits _ (keepBits _ X))
      rw [trim le_rfl]
    change r.exitRate i p X = r.exitRate i p (keepBits (a.topBit i) X)
    unfold Run.exitRate
    conv_lhs => simp only [eq]
  · intro Y _ e x _ k _
    have s : support p X = support p Y := by rw [support,support,Subtype.ext e]
    have g : gate a l p X x.1 k = gate a l p Y x.1 k := by rw [gate,gate,s]
    have f : contrasts a l p X x.1 k = contrasts a l p Y x.1 k := by rw [contrasts,contrasts,s]
    refine ⟨g,?_⟩
    have e' : r.contrasts p X x.1 k = r.contrasts p Y x.1 k := f
    change r.survival _ _ _ _ = r.survival _ _ _ _
    rw [Run.survival,Run.args,e']
    rfl
  · intro x hx k hk
    refine ⟨?_,survive _,?_,fun hg hm hw => strict hx hk hg hm hw,fun hg hm => surely hg hm⟩
    · change gate a l p X x.1 k ∈ Icc (0:ℝ) 1
      exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    change y ∈ lengths _ _ _ at hy
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hy
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hb.le
  · exact fun _ z _ => normal a l j p z X fun x hx => (ok.2 x hx).2

end Orient.Concrete
namespace Orient
theorem walls : Walls D := by
  exact fun _ _ _ v _ _ hu j _ _ => Concrete.gates v hu j
end Orient

import Orient.Swap.Str.Tests

/-! One-dimensional subdivision used by the concrete tests. The last
complete piece absorbs the remainder, even if there is only one piece. -/
noncomputable section
open Set Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

variable {h : ℕ} {l r : ℤ} {I J : Finset ℤ}

structure Division (h : ℕ) (I : Finset ℤ) (L : List (Finset ℤ)) : Prop where
  valid : ∀ A ∈ L, Block h A
  sub : ∀ A ∈ L, A ⊆ I
  cover : ∀ x ∈ I, ∃ A ∈ L, x ∈ A
  uniq : ∀ A ∈ L, ∀ B ∈ L, ∀ x ∈ A, x ∈ B → A = B

private def chunk (h : ℕ) (l r : ℤ) (n i : ℕ) :=
  Finset.Ico (l+i*h) (if i+1=n then r else l+(i+1)*h)

private lemma chunk_mem (hh : 0 < h) (d : (h:ℤ) ≤ r-l) (A : Finset ℤ) :
    A ∈ pieces h l r ↔ ∃ i < (r-l).toNat/h, chunk h l r ((r-l).toNat/h) i = A := by
  have k : 1 ≤ (r-l).toNat/h := (Nat.le_div_iff_mul_le hh).mpr (by omega)
  simp only [pieces,max_eq_right k,List.mem_map]
  let m := (r-l).toNat/h
  change (∃ x ∈ (Finset.range m).toList.flatMap (fun i : ℕ => [(i:ℤ)]),
    Finset.Ico (l+x*h) (if x+1=m then r else l+(x+1)*h) = A) ↔ _
  have z (i : ℕ) : (i:ℤ)+1 = m ↔ i+1 = m := by omega
  simp only [List.mem_flatMap,Finset.mem_toList,Finset.mem_range,List.mem_singleton,chunk]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,e⟩
    exact ⟨i,hi,by simpa only [z] using e⟩
  rintro ⟨i,hi,e⟩
  exact ⟨_,⟨i,hi,rfl⟩,by simpa only [z] using e⟩

private lemma lengths (hh : 0 < h) (d : (h:ℤ) ≤ r-l)
    {i : ℕ} (hi : i < (r-l).toNat/h) :
    let m := (r-l).toNat/h
    let u := l+(i:ℤ)*h
    let v := if i+1=m then r else l+(i+1:ℤ)*h
    l ≤ u ∧ v ≤ r ∧ (h:ℤ) ≤ v-u ∧ v-u ≤ 2*(h:ℤ) := by
  intro m u v
  have g : (i+1)*h ≤ (r-l).toNat := (Nat.le_div_iff_mul_le hh).mp hi
  rw [add_mul,one_mul] at g
  have t : ((i:ℤ)*h+h) ≤ r-l := by
    have k : ((i*h+h:ℕ):ℤ) ≤ r-l := by omega
    push_cast at k
    exact k
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  unfold v u
  split
  next e =>
    have b : (r-l).toNat < (i+1+1)*h :=
      (Nat.div_lt_iff_lt_mul hh).mp (by rw [e]; exact Nat.lt_succ_self _)
    simp only [add_mul,one_mul] at b
    have b' : r-l < ((i*h+h+h:ℕ):ℤ) := by omega
    push_cast at b'
    omega
  rw [add_mul,one_mul]
  omega

theorem division (hh : 0 < h) (d : (h:ℤ) ≤ r-l) :
    Division h (Finset.Ico l r) (pieces h l r) := by
  let n := (r-l).toNat/h
  constructor
  · intro A ha
    obtain ⟨i,hi,rfl⟩ := (chunk_mem hh d A).mp ha
    obtain ⟨_,_,a,b⟩ := lengths hh d hi
    have k : h ≤ (chunk h l r n i).card ∧ (chunk h l r n i).card ≤ 2*h := by
      rw [chunk,Int.card_Ico]
      dsimp only [n] at *
      omega
    refine ⟨?_,by exact_mod_cast k.1,by exact_mod_cast k.2⟩
    intro x hx y hy z xl yl
    rw [chunk,Finset.mem_Ico] at hx hy ⊢
    omega
  · intro A ha
    obtain ⟨i,hi,rfl⟩ := (chunk_mem hh d A).mp ha
    obtain ⟨a,b,_⟩ := lengths hh d hi
    exact Finset.Ico_subset_Ico a b
  · intro x hx
    rw [Finset.mem_Ico] at hx
    let j := (x-l).toNat/h
    have k : 1 ≤ n := (Nat.le_div_iff_mul_le hh).mpr (by omega)
    let i := min j (n-1)
    have hi : i < n := by unfold i; omega
    refine ⟨_,(chunk_mem hh d _).mpr ⟨i,hi,rfl⟩,?_⟩
    rw [chunk,Finset.mem_Ico]
    constructor
    · have p : i*h ≤ (x-l).toNat := (Nat.le_div_iff_mul_le hh).mp (min_le_left _ _)
      have b : ((i*h:ℕ):ℤ) ≤ x-l := by omega
      push_cast at b
      omega
    split
    · exact hx.2
    next e =>
      have g : j < i+1 := by change i+1 ≠ n at e; unfold i at e ⊢; omega
      have s := (Nat.div_lt_iff_lt_mul hh).mp g
      have p : x-l < (((i+1)*h:ℕ):ℤ) := by omega
      push_cast at p
      omega
  intro A ha B hb x ax bx
  obtain ⟨i,hi,rfl⟩ := (chunk_mem hh d A).mp ha
  obtain ⟨j,hj,rfl⟩ := (chunk_mem hh d B).mp hb
  have step (a b : ℕ) (hb : b < n) (le : a < b) (ha : x ∈ chunk h l r n a)
      (hc : x ∈ chunk h l r n b) : False := by
    rw [chunk,Finset.mem_Ico,ite_eq_right (by omega : a+1 ≠ n)] at ha
    rw [chunk,Finset.mem_Ico] at hc
    have t := mul_le_mul_of_nonneg_right (show (a:ℤ)+1 ≤ b by omega) (Int.natCast_nonneg h)
    omega
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (step _ _ hj lt ax bx).elim
  · rw [eq]
  exact (step _ _ hi gt bx ax).elim

def reflect (neg : Bool) (I : Finset ℤ) := if neg then I.image Neg.neg else I

lemma reflected {L : List (Finset ℤ)} (d : Division h I L) (neg : Bool) :
    Division h (reflect neg I) (L.map (reflect neg)) := by
  cases neg
  · rw [show reflect false = id from rfl,List.map_id]; exact d
  have e (A : Finset ℤ) (x : ℤ) : x ∈ reflect true A ↔ -x ∈ A := by
    simp [reflect,neg_eq_iff_eq_neg]
  constructor
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := List.mem_map.mp ha
    have c : (reflect true B).card = B.card := Finset.card_image_of_injective B neg_injective
    have a := d.valid B hb
    refine ⟨?_,by rw [c]; exact a.lower,by rw [c]; exact a.upper⟩
    intro x hx y hy z h₁ h₂
    exact (e ..).mpr (a.connected _ ((e ..).mp hy) _ ((e ..).mp hx) _ (by omega) (by omega))
  · intro A ha
    obtain ⟨B,hb,rfl⟩ := List.mem_map.mp ha
    exact fun x hx => (e ..).mpr (d.sub B hb ((e ..).mp hx))
  · intro x hx
    obtain ⟨A,ha,y⟩ := d.cover _ ((e ..).mp hx)
    exact ⟨_,List.mem_map.mpr ⟨A,ha,rfl⟩,(e ..).mpr y⟩
  intro A ha B hb x ax bx
  obtain ⟨C,hc,rfl⟩ := List.mem_map.mp ha
  obtain ⟨D,hd,rfl⟩ := List.mem_map.mp hb
  rw [d.uniq C hc D hd _ ((e ..).mp ax) ((e ..).mp bx)]

def Tiled (L : List (Finset Lattice)) (h : ℕ) (V : Finset Lattice) :=
  ∃ B, Partition V h B ∧ ∀ D ∈ B, D ∈ L

theorem tiled_product {L : List (Finset Lattice)} {s t : List (Finset ℤ)}
    (a : Division h I s) (b : Division h J t)
    (tests : ∀ A ∈ s, ∀ B ∈ t, A ×ˢ B ∈ L) : Tiled L h (I ×ˢ J) := by
  let T := (s.toFinset ×ˢ t.toFinset).image (fun z => z.1 ×ˢ z.2)
  have e D : D ∈ T ↔ ∃ A ∈ s, ∃ B ∈ t, A ×ˢ B = D := by
    simp only [T,Finset.mem_image,Prod.exists,Finset.mem_product,List.mem_toFinset]
    grind
  refine ⟨T,⟨?_,?_,?_⟩,?_⟩
  · ext ⟨x,y⟩
    rw [Finset.mem_biUnion,Finset.mem_product]
    constructor
    · rintro ⟨D,d,m⟩
      obtain ⟨A,ha,B,hb,rfl⟩ := (e D).mp d
      obtain ⟨i,k⟩ := Finset.mem_product.mp m
      exact ⟨a.sub _ ha i,b.sub _ hb k⟩
    rintro ⟨u,v⟩
    obtain ⟨A,ha,i⟩ := a.cover _ u
    obtain ⟨B,hb,k⟩ := b.cover _ v
    exact ⟨_,(e _).mpr ⟨A,ha,B,hb,rfl⟩,Finset.mem_product.mpr ⟨i,k⟩⟩
  · intro D hd F hf ne
    obtain ⟨A,ha,B,hb,rfl⟩ := (e D).mp hd
    obtain ⟨C,hc,E,he,rfl⟩ := (e F).mp hf
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ hx hy
    obtain ⟨i,j⟩ := Finset.mem_product.mp hx
    obtain ⟨k,l⟩ := Finset.mem_product.mp hy
    exact ne (by rw [a.uniq _ ha _ hc _ i k,b.uniq _ hb _ he _ j l])
  · intro D hd
    obtain ⟨A,ha,B,hb,rfl⟩ := (e D).mp hd
    exact ⟨_,_,rfl,a.valid _ ha,b.valid _ hb⟩
  intro D hd
  obtain ⟨A,ha,B,hb,rfl⟩ := (e D).mp hd
  exact tests _ ha _ hb

end Orient.Swap.Str

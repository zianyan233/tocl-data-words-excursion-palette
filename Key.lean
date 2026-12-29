import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/- Finite palette argument. A channel is a boundary state with a fixed
   direction of inequality, possibly with the two coordinates exchanged. -/
namespace Excursions
open Finset
open scoped Classical
noncomputable section

theorem cross {a b x y : ℕ} (h : a < b) (k : y < x) :
    a*x + b*y < a*y + b*x := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt k
  rw [hd, he]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem cyclic_gain {a b c x y z : ℕ} (ab : a < b) (bc : b < c)
    (xy : y < x) (yz : z < y) :
    a*x + b*y + c*z < a*y + b*z + c*x ∧
    a*x + b*y + c*z < a*z + b*x + c*y := by
  have h := cross ab xy
  have i := cross bc (yz.trans xy)
  have j := cross bc yz
  have k := cross ab (yz.trans xy)
  omega

abbrev Rel := ℕ → ℕ → Prop
def Clean (r : Rel) := ∀ ⦃a b c x y z⦄, r a x → r b y → r c z →
  a < b → b < c → y < x → z < y → False
def MonoPairs (r : Rel) := ∀ ⦃a b x y⦄, r a x → r b y → a < b → y < x → False

def pairs (s : Finset ℕ) (r : Rel) :=
  (s ×ˢ s).filter fun p => r p.1 p.2

theorem inside {s : Finset ℕ} {r : Rel} {p : ℕ × ℕ} :
    p ∈ pairs s r ↔ (p.1 ∈ s ∧ p.2 ∈ s) ∧ r p.1 p.2 := by
  simp [pairs]

theorem mono_bound (s : Finset ℕ) (r : Rel) (m : MonoPairs r) :
    (pairs s r).card ≤ 2*s.card := by
  let later := fun p : ℕ × ℕ => ∃ t, p.2 < t ∧ r p.1 t
  let f := fun p : ℕ × ℕ => (if later p then (1,p.2) else (0,p.1) : ℕ × ℕ)
  have h : (pairs s r).card ≤ (range 2 ×ˢ s).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨⟨u,v⟩,_⟩ := inside.mp hp
      by_cases a : later p <;> simp [f,a,u,v]
    · rintro ⟨a,x⟩ ha ⟨b,y⟩ hb eq
      have u := (inside.mp ha).2
      have v := (inside.mp hb).2
      change r a x at u
      change r b y at v
      by_cases h : later (a,x) <;> by_cases k : later (b,y) <;>
        simp [f,h,k] at eq
      · subst y
        obtain ⟨t,ht,rt⟩ := h
        obtain ⟨w,hw,rw⟩ := k
        rcases lt_trichotomy a b with l|l|l
        · exact (m rt v l ht).elim
        · rw [l]
        · exact (m rw u l hw).elim
      · subst b
        rcases lt_trichotomy x y with l|l|l
        · exact (h ⟨y,l,v⟩).elim
        · rw [l]
        · exact (k ⟨x,l,u⟩).elim
  simpa using h

theorem clean_bound (s : Finset ℕ) (r : Rel) (h : Clean r) :
    (pairs s r).card ≤ 4*s.card := by
  let pred := fun b y => ∃ a x, r a x ∧ a < b ∧ y < x
  let u : Rel := fun b y => r b y ∧ ¬ pred b y
  let v : Rel := fun b y => r b y ∧ pred b y
  have a : MonoPairs u := by
    intro i j x y e f l k
    exact f.2 ⟨i,x,e.1,l,k⟩
  have b : MonoPairs v := by
    intro i j x y e f l k
    obtain ⟨p,q,g,d,t⟩ := e.2
    exact h g e.1 f.1 d l t k
  have sub : pairs s r ⊆ pairs s u ∪ pairs s v := by
    intro p hp
    obtain ⟨d,e⟩ := inside.mp hp
    by_cases k : pred p.1 p.2
    · exact mem_union_right _ (inside.mpr ⟨d,e,k⟩)
    · exact mem_union_left _ (inside.mpr ⟨d,e,k⟩)
  have w := (card_le_card sub).trans (card_union_le _ _)
  have i := mono_bound s u a
  have j := mono_bound s v b
  omega

variable {I : Type} (q : Finset I) (r : I → Rel)
def Adj (a b : ℕ) := ∃ i ∈ q, r i a b
def nbr (s : Finset ℕ) (x : ℕ) := s.filter (Adj q r x)

lemma smul_eq_mul (n k : ℕ) : n • k = n*k := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ih, Nat.succ_mul]

theorem small (h : ∀ i ∈ q, Clean (r i)) (s : Finset ℕ) (ne : s.Nonempty) :
    ∃ x ∈ s, (nbr q r s x).card ≤ 4*q.card := by
  let E := pairs s (Adj q r)
  have sub : E ⊆ q.biUnion (fun i => pairs s (r i)) := by
    intro p hp
    obtain ⟨a,i,b,c⟩ := inside.mp hp
    exact mem_biUnion.mpr ⟨i,b,inside.mpr ⟨a,c⟩⟩
  have bound : E.card ≤ s.card * (4*q.card) := by
    calc
      _ ≤ ∑ i ∈ q, (pairs s (r i)).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _i ∈ q, 4*s.card := sum_le_sum fun i hi => clean_bound s _ (h i hi)
      _ = _ := by rw [sum_const, smul_eq_mul]; ring
  have cnt := card_eq_sum_card_fiberwise (s := E) (t := s) (f := Prod.fst)
    (fun _ hp => (inside.mp hp).1.1)
  obtain ⟨x,hx,min⟩ := s.exists_min_image (fun a => (nbr q r s a).card) ne
  refine ⟨x,hx,?_⟩
  have low : s.card * (nbr q r s x).card ≤ E.card := by
    rw [cnt, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro a ha
    refine (min a ha).trans ?_
    apply card_le_card_of_injOn (fun b => (a,b))
    · intro b hb
      obtain ⟨u,v⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨inside.mpr ⟨⟨ha,u⟩,v⟩,rfl⟩
    · intro b _ c _ e
      exact congrArg Prod.snd e
  exact Nat.le_of_mul_le_mul_left (low.trans bound) (card_pos.mpr ne)

theorem palette (h : ∀ i ∈ q, Clean (r i))
    (sym : ∀ x y, Adj q r x y → Adj q r y x) (irr : ∀ x, ¬ Adj q r x x)
    (s : Finset ℕ) :
    ∃ f : ℕ → ℕ, (∀ x ∈ s, f x ≤ 4*q.card) ∧
      ∀ x ∈ s, ∀ y ∈ s, Adj q r x y → f x ≠ f y := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|n
    · subst s
      exact ⟨fun _ => 0, by simp⟩
    obtain ⟨x,hx,bd⟩ := small q r h s n
    obtain ⟨g,b,p⟩ := ih _ (erase_ssubset hx)
    have lt : ((nbr q r s x).image g).card < (range (4*q.card+1)).card := by
      rw [card_range]
      exact Nat.lt_succ_of_le (card_image_le.trans bd)
    obtain ⟨c,hc,miss⟩ := exists_mem_notMem_of_card_lt_card lt
    have diff : ∀ y ∈ s, Adj q r x y → c ≠ g y := by
      intro y hy e eq
      exact miss (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,e⟩,eq.symm⟩)
    refine ⟨fun y => if y = x then c else g y, ?_, ?_⟩
    · intro y hy
      dsimp only
      split
      · exact Nat.le_of_lt_succ (mem_range.mp hc)
      · exact b y (mem_erase.mpr ⟨by assumption,hy⟩)
    · intro a ha d hd e
      by_cases u : a = x
      · subst a
        have v : d ≠ x := fun eq => irr x (eq ▸ e)
        simpa [v] using diff d hd e
      by_cases v : d = x
      · subst d
        simpa [u] using (diff a ha (sym _ _ e)).symm
      simpa [u,v] using p a (mem_erase.mpr ⟨u,ha⟩) d (mem_erase.mpr ⟨v,hd⟩) e

/-- A numerical consequence of maximality: for three transitions with disjoint
    left and right endpoints at least one cyclic reconnection cannot gain. -/
def Optimal (t : Rel) := ∀ ⦃a b c x y z⦄, t a x → t b y → t c z →
  a < b → b < c → y < x → z < y → (c < z ∨ x < a) →
  a*y+b*z+c*x ≤ a*x+b*y+c*z ∨ a*z+b*x+c*y ≤ a*x+b*y+c*z

def Oriented (t : Rel) := (∀ a b, t a b → a < b) ∨ (∀ a b, t a b → b < a)

theorem optimal_clean {t : Rel} (h : Optimal t) (d : Oriented t) : Clean t := by
  intro a b c x y z i j k ab bc xy yz
  have sep : c < z ∨ x < a := d.elim (fun g => Or.inl (g c z k)) (fun g => Or.inr (g a x i))
  obtain ⟨l,m⟩ := cyclic_gain ab bc xy yz
  exact (h i j k ab bc xy yz sep).elim (not_le.mpr l) (not_le.mpr m)

theorem optimal_palette (h : ∀ i ∈ q, Optimal (r i) ∧ Oriented (r i))
    (sym : ∀ x y, Adj q r x y → Adj q r y x) (s : Finset ℕ) :
    ∃ f : ℕ → ℕ, (∀ x ∈ s, f x ≤ 4*q.card) ∧
      ∀ x ∈ s, ∀ y ∈ s, Adj q r x y → f x ≠ f y := by
  apply palette q r (fun i hi => optimal_clean (h i hi).1 (h i hi).2) sym
  rintro x ⟨i,hi,e⟩
  rcases (h i hi).2 with u|u <;> exact (Nat.lt_irrefl x) (u x x e)

theorem local_cap (n removed : ℕ) (h : removed ≤ 3) :
    removed < min 4 n ↔ removed < n := by omega

/-- One class may be the current one. Outside it only two neighbours
    can have to be discarded. -/
theorem bucket_cap (n self near : ℕ) (hs : self ≤ 1) (hn : near ≤ 2) :
    near < min 4 n - self ↔ near < n - self := by omega
end
#print axioms optimal_palette
#print axioms local_cap
#print axioms bucket_cap
#print axioms cyclic_gain
#print axioms mono_bound
#print axioms clean_bound
#print axioms small
#print axioms palette
end Excursions

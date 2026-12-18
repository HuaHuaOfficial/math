import Mathlib

/-! Miller products with leading coefficients (so evaluation also works
on the diagonal). All signs below come from integral point symbols.
The target is written additively; the application takes Additive Ωˣ. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace DotsWeil
variable {A D : Type*} [AddCommGroup A] [AddCommGroup D]

def edge (f:A→D) (x y:A) : D := f x + f y - f (x+y)

/-- Normalized chord evaluation, including the sign on collisions. -/
structure Symbols (A D:Type*) [AddCommGroup A] [AddCommGroup D] where
  c : A→A→A→D
  s : A→A→D
  left : ∀ p z, c 0 p z=0
  origin : ∀ p q, c p q 0=0
  symm : ∀ p q z,c p q z=c q p z
  sign0 : ∀ p,s 0 p=0
  sign_end : ∀ p,s p 0=0
  order : ∀ p q,s p q+s p q=0
  recip : ∀ p q x y, edge (c p q) x y =
    edge (c x y) p q + edge (fun t=>edge (s t) x y) p q
  assoc : ∀ p q r z,c p q z+c (p+q) r z=c q r z+c p (q+r) z

namespace Symbols

variable (C:Symbols A D)

def mill (n:ℕ) (p z:A) : D := ∑ j∈Finset.range n,C.c (j • p) p z
def pair (n:ℕ) (p z:A) : D := C.mill n p z-C.mill n z p

theorem mill_step (n:ℕ) (p z:A) : C.mill (n+1) p z=C.mill n p z+C.c (n • p) p z :=
  Finset.sum_range_succ _ _

@[simp] theorem mill_left (n:ℕ) (p:A) : C.mill n 0 p=0 := by
  simp [mill,C.left]

@[simp] theorem mill_origin (n:ℕ) (p:A) : C.mill n p 0=0 := by
  simp [mill,C.origin]

theorem rect (a b p q z:A) :
    C.c a b z + C.c (a+b) (p+q) z + C.c p q z =
      C.c a p z + C.c b q z + C.c (a+p) (b+q) z := by
  have h:C.c a b z+C.c (a+b) p z=C.c a p z+C.c (a+p) b z:=by
    rw [C.assoc,C.assoc,C.symm b p,add_comm b p]
  calc
    _ = C.c a b z+(C.c p q z+C.c (a+b) (p+q) z) := by abel
    _ = (C.c a b z+C.c (a+b) p z)+C.c (a+b+p) q z := by
      rw [←C.assoc,←add_assoc (C.c a b z)]
    _ = C.c a p z+(C.c (a+p) b z+C.c (a+p+b) q z) := by
      rw [h,add_right_comm a b p,add_assoc]
    _ = _ := by rw [C.assoc,←add_assoc (C.c a p z)]

theorem mill_add (n:ℕ) (p q z:A) :
    C.mill n (p+q) z + n • C.c p q z =
      C.mill n p z + C.mill n q z + C.c (n • p) (n • q) z := by
  induction n with
  | zero => simp [mill,C.left]
  | succ n ih =>
    rw [mill_step,mill_step,mill_step,smul_add,succ_nsmul,succ_nsmul,succ_nsmul]
    calc
      _ = (C.mill n (p+q) z + n • C.c p q z) +
        C.c (n • p+n • q) (p+q) z + C.c p q z := by abel
      _ = C.mill n p z + C.mill n q z +
        (C.c (n • p) (n • q) z + C.c (n • p+n • q) (p+q) z + C.c p q z) := by
          rw [ih];abel
      _ = _ := by rw [C.rect];abel

theorem test (n:ℕ) (p x y:A) :
    edge (C.mill n p) x y =
      n • (C.c x y p + edge (C.s p) x y) -
        (C.c x y (n • p) + edge (C.s (n • p)) x y) := by
  induction n with
  | zero => simp [edge,mill,C.origin,C.sign0]
  | succ n ih =>
    have he:edge (C.mill (n+1) p) x y =
        edge (C.mill n p) x y+edge (C.c (n • p) p) x y:=by
      unfold edge
      simp only [C.mill_step]
      abel
    rw [he,ih,C.recip]
    simp only [edge,succ_nsmul]
    abel

variable {n:ℕ}

theorem signed (hn:Even n) (p q:A) : n • C.s p q=0 := by
  obtain ⟨a,rfl⟩:=hn
  rw [add_smul,←smul_add,C.order,smul_zero]

theorem test_even (hn:Even n) (p x y:A) :
    edge (C.mill n p) x y =
      n • C.c x y p - (C.c x y (n • p) + edge (C.s (n • p)) x y) := by
  rw [C.test,smul_add]
  have h:n • edge (C.s p) x y=0:=by
    simp only [edge,smul_sub,smul_add,C.signed hn,add_zero,sub_zero]
  rw [h,add_zero]

theorem test_killed (hn:Even n) {p:A} (hp:n • p=0) (x y:A) :
    edge (C.mill n p) x y=n • C.c x y p := by
  rw [C.test_even hn,hp,C.origin]
  simp [edge,C.sign0]

theorem double_test (hn:Even n) (k:ℕ) (p q:A) :
    k • C.mill n p q-C.mill n p (k • q)=
      n • C.mill k q p-C.mill k q (n • p)-k • C.s (n • p) q+C.s (n • p) (k • q) := by
  induction k with
  | zero =>
    simp [mill,C.origin,C.sign_end]
  | succ k ih =>
    calc
      _ = (k • C.mill n p q-C.mill n p (k • q)) + edge (C.mill n p) (k • q) q := by
        rw [succ_nsmul,succ_nsmul,edge];abel
      _ = _ := by
        rw [ih,C.test_even hn,C.mill_step,C.mill_step]
        simp only [edge,succ_nsmul,smul_add]
        abel

theorem mill_balance (hn:Even n) (p q:A) :
    n • C.mill n p q-C.mill n p (n • q)=
      n • C.mill n q p-C.mill n q (n • p)+C.s (n • p) (n • q) := by
  rw [C.double_test hn,C.signed hn,sub_zero]

end Symbols
end DotsWeil

#print axioms DotsWeil.Symbols.mill_add
#print axioms DotsWeil.Symbols.test_killed
#print axioms DotsWeil.Symbols.mill_balance

end

/-! Bilinear pairings on the actual kernels; no prior pairing,
nondegeneracy, or duality assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsWeil.Symbols
variable {A D : Type*} [AddCommGroup A] [AddCommGroup D] (C:Symbols A D)
variable {n:ℕ} {p q z:A}

@[simp] theorem alternating (n:ℕ) (p:A) : C.pair n p p=0 := sub_self _
@[simp] theorem at_null (n:ℕ) (p:A) : C.pair n p 0=0 := by simp [pair]
theorem swapped (n:ℕ) (p q:A) : C.pair n p q= -C.pair n q p := by rw [pair,pair,neg_sub]

theorem pair_first (hn:Even n) (hp:n • p=0) (hq:n • q=0) (hz:n • z=0) :
    C.pair n (p+q) z=C.pair n p z+C.pair n q z := by
  have h₁:=C.mill_add n p q z
  rw [hp,hq,C.left,add_zero] at h₁
  have h₂:=C.test_killed hn hz p q
  rw [edge] at h₂
  simp only [pair,eq_sub_iff_add_eq.mpr h₁,←h₂]
  abel

theorem pair_second (hn:Even n) (hp:n • p=0) (hq:n • q=0) (hz:n • z=0) :
    C.pair n p (q+z)=C.pair n p q+C.pair n p z := by
  rw [C.swapped,C.pair_first hn hq hz hp,C.swapped n p q,C.swapped n p z]
  abel

theorem killed (hn:Even n) (hp:n • p=0) (hq:n • q=0) :
    n • C.pair n p q=0 := by
  have he:=C.mill_balance hn p q
  simp only [hp,hq,mill_origin,sub_zero,C.sign0,add_zero] at he
  rw [pair,smul_sub,he,sub_self]

theorem mill_concat (j t:ℕ) (p z:A) :
    C.mill (j+t) p z=C.mill j p z+C.mill t p z+C.c (j • p) (t • p) z := by
  induction t with
  | zero => simp [mill,C.symm (j • p) 0,C.left]
  | succ t ht =>
    rw [←Nat.add_assoc,C.mill_step,ht,C.mill_step (t),add_smul,succ_nsmul]
    have k:=C.assoc (j • p) (t • p) p z
    calc
      _ = C.mill j p z+C.mill t p z+
          (C.c (j • p) (t • p) z+C.c (j • p+t • p) p z) := by abel
      _ = _ := by rw [k];abel

theorem mill_mul (n t:ℕ) (p z:A) :
    C.mill (n*t) p z=n • C.mill t p z+C.mill n (t • p) z := by
  induction n with
  | zero => simp [mill]
  | succ n ih =>
    rw [Nat.succ_mul,C.mill_concat,ih,succ_nsmul,C.mill_step n,mul_smul]
    abel

theorem lower (hn:Even n) (hp:n • p=0) (q:A) :
    C.pair (n*2) q p=C.pair n (q+q) p := by
  have he:=C.test_killed hn hp q q
  rw [edge] at he
  have hz (w:A) : C.mill (n*2) p w=C.mill n p w+C.mill n p w:=by
    rw [mul_comm,C.mill_mul,hp,mill_left,add_zero,two_smul]
  have hq:C.mill 2 q p=C.c q q p:=by
    simp [mill,Finset.sum_range_succ,C.left]
  rw [pair,pair,hz,C.mill_mul,hq,two_smul,←he]
  abel

theorem two_compat (hn:Even n) (hp:(n*2) • p=0) (hq:(n*2) • q=0) :
    C.pair n (p+p) (q+q)=C.pair (n*2) p q+C.pair (n*2) p q := by
  have he:n • (q+q)=0:=by rwa [←two_smul ℕ,←mul_smul]
  rw [←C.lower hn he,C.pair_second (show Even (n*2) from ⟨n,by omega⟩) hp hq hq]

theorem base_two (p q:A) : C.pair 2 p q=C.c p p q - C.c q q p := by
  simp [pair,mill,Finset.sum_range_succ,C.left]

end DotsWeil.Symbols

#print axioms DotsWeil.Symbols.pair_first
#print axioms DotsWeil.Symbols.pair_second
#print axioms DotsWeil.Symbols.killed
#print axioms DotsWeil.Symbols.two_compat

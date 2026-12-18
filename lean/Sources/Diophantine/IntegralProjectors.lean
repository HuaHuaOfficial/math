import DotsCharacterSystems

/-! CP112. Integral trace and anti-trace maps on the actual primary
quotients. The sum of their transfers is twice the identity, not the
identity; the factor of two cannot be dropped integrally. -/
noncomputable section
namespace DotsCurve.Center.System
open AstraSelmer
open scoped Classical

section Elementary
variable {G : Type} [AddCommGroup G]

def sumMap (G : Type) [AddCommGroup G] : G × G →+ G :=
  AddMonoidHom.fst G G + AddMonoidHom.snd G G

def diffMap (G : Type) [AddCommGroup G] : G × G →+ G :=
  AddMonoidHom.fst G G - AddMonoidHom.snd G G

def dup (G : Type) [AddCommGroup G] : G →+ G × G :=
  (AddMonoidHom.id G).prod (AddMonoidHom.id G)

def skew (G : Type) [AddCommGroup G] : G →+ G × G :=
  (AddMonoidHom.id G).prod (-(AddMonoidHom.id G))

theorem sum_action (a : ℤˣ) (f : G →+ G) (P : G × G) :
    sumMap G (pairOp a f P) = f (sumMap G P) := by
  unfold pairOp
  split <;> simp [sumMap,add_comm]

theorem diff_action (a : ℤˣ) (f : G →+ G) (P : G × G) :
    diffMap G (pairOp a f P) = twistOp a f (diffMap G P) := by
  unfold pairOp twistOp
  split <;> simp [diffMap,neg_sub]

theorem dup_action (a : ℤˣ) (f : G →+ G) (P : G) :
    dup G (f P) = pairOp a f (dup G P) := by
  unfold pairOp
  split <;> simp [dup]

theorem skew_action (a : ℤˣ) (f : G →+ G) (P : G) :
    skew G (twistOp a f P) = pairOp a f (skew G P) := by
  unfold pairOp twistOp
  split <;> simp [skew]
end Elementary

variable (D : System) (χ : Quad ℚ)

def tr : Map (D.paired χ) D where
  f := sumMap D.A
  g v := sumMap (D.B v)
  eq _ := sum_action _ _
  eqv _ _ := sum_action _ _
  map _ _ := map_add _ _ _

def atr : Map (D.paired χ) (D.twist χ) where
  f := diffMap D.A
  g v := diffMap (D.B v)
  eq _ := diff_action _ _
  eqv _ _ := diff_action _ _
  map _ _ := map_sub _ _ _

def diag : Map D (D.paired χ) where
  f := dup D.A
  g v := dup (D.B v)
  eq _ := dup_action _ _
  eqv _ _ := dup_action _ _
  map _ _ := rfl

def skewDiag : Map (D.twist χ) (D.paired χ) where
  f := skew D.A
  g v := skew (D.B v)
  eq _ := skew_action _ _
  eqv _ _ := skew_action _ _
  map v P := Prod.ext rfl (map_neg (D.r v) P)

theorem projectors (x : (D.paired χ).Sel) :
    (D.diag χ).onSel ((D.tr χ).onSel x) +
    (D.skewDiag χ).onSel ((D.atr χ).onSel x) = 2 • x := by
  rw [← Map.onSel_comp,← Map.onSel_comp]
  apply Map.add_eq_multiple
  intro P
  change (P.1 + P.2,P.1 + P.2) + (P.1 - P.2,-(P.1-P.2)) = (2:ℕ) • (P : D.A × D.A)
  rcases P with ⟨p,q⟩
  change (p+q,p+q) + (p-q,-(p-q)) = (2:ℕ) • (p,q)
  rw [two_nsmul]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> abel

theorem trace_kernel [Finite (D.twist χ).Sel] (x : (D.paired χ).Sel)
    (h : (D.tr χ).onSel x = 0) :
    (Nat.card (D.twist χ).Sel * 2) • x = 0 := by
  rw [mul_smul,← D.projectors χ,h,map_zero,zero_add,←map_nsmul,card_nsmul_eq_zero',map_zero]

end DotsCurve.Center.System
#print axioms DotsCurve.Center.System.projectors
#print axioms DotsCurve.Center.System.trace_kernel

import DotsWeilLaw

/-! Group-theoretic rigidity of the associator. The four geometric
halves cannot all be separated by a character with finite kernel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace DotsWeil
open Function Set
variable {A D:Type*} [AddCommGroup A] [AddCommGroup D]

def defect (c:A→A→A→D) (p q r z:A) :=
  c p q z+c (p+q) r z-(c q r z+c p (q+r) z)

theorem defect_add {c:A→A→A→D} {s:A→A→D}
    (recip:∀p q x y,edge (c p q) x y =
       edge (c x y) p q + edge (fun t=>edge (s t) x y) p q)
    (p q r x y:A) :
    defect c p q r (x+y)=defect c p q r x+defect c p q r y := by
  have he:edge (defect c p q r) x y=0:=by
    calc
      _ = edge (c p q) x y + edge (c (p+q) r) x y -
          (edge (c q r) x y + edge (c p (q+r)) x y) := by
            unfold edge defect
            abel
      _ = 0 := by
        rw [recip p q,recip (p+q) r,recip q r,recip p (q+r)]
        simp only [edge,add_assoc p q r]
        abel
  exact (sub_eq_zero.mp he).symm

def associated {c:A→A→A→D} {s:A→A→D}
    (recip:∀p q x y,edge (c p q) x y =
       edge (c x y) p q + edge (fun t=>edge (s t) x y) p q)
    (p q r:A): A →+ D where
  toFun := defect c p q r
  map_zero' := by
    have h:=defect_add recip p q r 0 0
    rw [zero_add] at h
    exact add_left_cancel ((add_zero _).trans h) |>.symm
  map_add' := defect_add recip p q r

theorem infinite_zero (f:A →+ D)
    (hh:∀x:A,∃y:A,y+y=x)
    (hA:Nat.card {t:A // t+t=0}=4)
    (hD:∀x y:D,x+x=0→y+y=0→(x=0↔y=0)→x=y) :
    Set.Infinite {x:A|f x=0} := by
  classical
  let K := {x:A // f x=0}
  let J := {t:A // t+t=0}
  have : Nonempty K:=⟨⟨0,map_zero f⟩⟩
  choose a ha using hh
  let b:J×K→A:=fun z=>z.1.val+a z.2.val
  have hb (z:J×K):b z+b z=z.2.val:=by
    unfold b
    rw [add_add_add_comm,z.1.property,ha,zero_add]
  have hf (z:J×K):f (b z)+f (b z)=0 := by rw [←map_add,hb];exact z.2.property
  let e:J×K→Bool×K:=fun z=>
    (decide (f (b z)=0),⟨b z-invFun f (f (b z)),by
       rw [map_sub,invFun_eq (f:=(f:A→D)) ⟨b z,rfl⟩,sub_self]⟩)
  have he:Injective e:=by
    rintro x y h
    have h₁: (f (b x)=0 ↔ f (b y)=0):=by
      simpa [e] using congrArg Prod.fst h
    have h₂:b x-invFun f (f (b x))=b y-invFun f (f (b y)):=
      congrArg (fun z:Bool×K=>z.2.val) h
    rw [hD _ _ (hf x) (hf y) h₁] at h₂
    simp only [sub_eq_add_neg] at h₂
    have h₃:=add_right_cancel h₂
    have h₄:x.2.val=y.2.val := by rw [←hb x,←hb y,h₃]
    exact Prod.ext (Subtype.ext (by
      dsimp only [b] at h₃
      rw [h₄] at h₃
      exact add_right_cancel h₃)) (Subtype.ext h₄)
  intro h
  have : Finite K:=h.to_subtype
  have hK:0<Nat.card K:=Nat.card_pos
  have hc:=Nat.card_le_card_of_injective e he
  change Nat.card J=4 at hA
  rw [Nat.card_prod,Nat.card_prod,hA,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at hc
  omega

end DotsWeil
#print axioms DotsWeil.defect_add
#print axioms DotsWeil.infinite_zero

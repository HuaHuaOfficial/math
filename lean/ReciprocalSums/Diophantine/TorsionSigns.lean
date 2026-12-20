import ReciprocalSums.Diophantine.StepGate

/-! Two actual coordinates, fixed by the split roots (1,0) and (0,0).
A pair of characters in the tower will not use an arbitrary basis. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.Selmer Filter
open scoped Classical Topology
variable {m : ℚ} (hm : m≠0) (hl : m≠1)

def bit (u : ℤˣ) : Scalar := if u=1 then 0 else 1
def signPoint (u v : ℤˣ) : GeomTwo m :=
  ⟨geomTor hm hl u v,by
    change (2:ℕ) • geomTor hm hl u v=0
    rw [two_smul];exact geomTor_double hm hl u v⟩

theorem signPoint_surj (P : GeomTwo m) : ∃ u v, signPoint hm hl u v=P := by
  obtain ⟨u,v,h⟩ := torsion_surjective (emb_zero hm) (emb_one hl) P.val
    (by rw [←two_smul ℕ];exact P.property)
  exact ⟨u,v,Subtype.ext h⟩

theorem bit_mul (u v : ℤˣ) : bit (u*v)=bit u+bit v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> decide

theorem bit_inj : Function.Injective bit := by
  intro u v
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> decide

theorem bit_surj : Function.Surjective bit := by
  intro y
  rcases bit_dichotomy y with rfl | rfl
  · exact ⟨1,by decide⟩
  exact ⟨-1,by decide⟩

def readSigns (P : GeomTwo m) : Scalar × Scalar :=
  let e := (torsionEquiv (emb_zero hm) (emb_one hl)).symm
    ⟨P.val,by rw [←two_smul ℕ];exact P.property⟩
  (bit e.1,bit e.2)

theorem read_signPoint (u v : ℤˣ) :
    readSigns hm hl (signPoint hm hl u v)=(bit u,bit v) := by
  have he := (torsionEquiv (emb_zero hm) (emb_one hl)).symm_apply_apply (u,v)
  exact congrArg (fun e => (bit e.1,bit e.2)) he

def signs : GeomTwo m ≃+ Scalar × Scalar :=
  AddEquiv.ofBijective
    ({
      toFun := readSigns hm hl
      map_zero' := by
        rw [←show signPoint hm hl 1 1=0 from Subtype.ext (tor11 (emb_zero hm) (emb_one hl)),read_signPoint]
        rfl
      map_add' := by
        intro P Q
        obtain ⟨u,v,rfl⟩ := signPoint_surj hm hl P
        obtain ⟨a,b,rfl⟩ := signPoint_surj hm hl Q
        have he : signPoint hm hl u v+signPoint hm hl a b=signPoint hm hl (u*a) (v*b) :=
          Subtype.ext (torsion_mul (emb_zero hm) (emb_one hl) u v a b).symm
        rw [he,read_signPoint,read_signPoint,read_signPoint,bit_mul,bit_mul]
        rfl } : GeomTwo m →+ Scalar × Scalar)
    (by
      constructor
      · intro P Q e
        change readSigns hm hl P=readSigns hm hl Q at e
        obtain ⟨u,v,rfl⟩ := signPoint_surj hm hl P
        obtain ⟨a,b,rfl⟩ := signPoint_surj hm hl Q
        rw [read_signPoint,read_signPoint,Prod.mk.injEq] at e
        rw [bit_inj e.1,bit_inj e.2]
      rintro ⟨x,y⟩
      obtain ⟨a,rfl⟩ := bit_surj x
      obtain ⟨b,rfl⟩ := bit_surj y
      exact ⟨signPoint hm hl a b,read_signPoint hm hl a b⟩)

end ReciprocalSums.EllipticCurves.Tower

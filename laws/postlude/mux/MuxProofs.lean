module

public import Lynx
public import Erlang.lists
public import Elixir.Zeroconf.Bonjour.Wire.Header
public import Elixir.Zeroconf.Bonjour.Wire.Frame
public import Elixir.Zeroconf.Bonjour.Machine.Mux
public import Elixir.Zeroconf.Bonjour.MuxLawsTest

@[expose] public section

namespace MuxProofs

private def bin (bs : List UInt8) : Lynx.Term :=
  .bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)

private theorem is_binary_bin (bs : List UInt8) :
    Erlang.erlang.«is_binary/1» (bin bs) = .ok Lynx.Term.true := rfl

private theorem byte_size_bin (bs : List UInt8) :
    Erlang.erlang.«byte_size/1» (bin bs) = .ok (.integer bs.length) := by
  simp [bin, Erlang.erlang.«byte_size/1», ByteArray.size]

private theorem append_bin (a b : List UInt8) :
    Lynx.Term.Bitstring.append (bin a) (bin b) = .ok (bin (a ++ b)) := by
  simp [bin, Lynx.Term.Bitstring.append_bytes]

private theorem binarySegment_all_bin (bs : List UInt8) :
    Lynx.Term.Bitstring.binarySegment (bin bs) (.atom "all") 8 = .ok (bin bs) := by
  have hbits : Lynx.Term.Bitstring.bitSize ⟨bs.toArray⟩ 0 % 8 = 0 := by
    simp only [Lynx.Term.Bitstring.bitSize]
    by_cases h : (ByteArray.mk bs.toArray).size = 0 <;> simp [h]
  simp [bin, Lynx.Term.Bitstring.binarySegment, hbits]

private theorem binarySegment_exact8 (bs : List UInt8) (hlen : bs.length = 8) :
    Lynx.Term.Bitstring.binarySegment (bin bs) (.integer 8) 8 = .ok (bin bs) := by
  have hsz : (ByteArray.mk bs.toArray).size = 8 := by simp [ByteArray.size, hlen]
  have hbits : 8 * 8 ≤ Lynx.Term.Bitstring.bitSize ⟨bs.toArray⟩ 0 := by
    simp [Lynx.Term.Bitstring.bitSize, hsz]
  have hblen : (Lynx.Term.Bitstring.toBits ⟨bs.toArray⟩ 0).length = 64 := by
    rw [Lynx.Term.Bitstring.toBits_length_aligned, hsz]
  simp [bin, Lynx.Term.Bitstring.binarySegment, hbits,
    List.take_of_length_le (show (Lynx.Term.Bitstring.toBits ⟨bs.toArray⟩ 0).length ≤ 64 by omega),
    Lynx.Term.Bitstring.ofBits_toBits_aligned]

private def u64BeBytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat ((n / 72057594037927936) % 256),
   UInt8.ofNat ((n / 281474976710656) % 256),
   UInt8.ofNat ((n / 1099511627776) % 256),
   UInt8.ofNat ((n / 4294967296) % 256),
   UInt8.ofNat ((n / 16777216) % 256),
   UInt8.ofNat ((n / 65536) % 256),
   UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat (n % 256)]

private def u32BeBytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat ((n / 16777216) % 256),
   UInt8.ofNat ((n / 65536) % 256),
   UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat (n % 256)]

private theorem ui8_ofNat_toNat (x : Nat) (hx : x < 256) : (UInt8.ofNat x).toNat = x := by
  change (BitVec.ofNat 8 x).toNat = x
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hx

private theorem u32BeBytes_foldl (n : Nat) (hn : n < 2 ^ 32) :
    (u32BeBytes n).foldl (fun (value : Nat) byte => value * 256 + byte.toNat) 0 = n := by
  simp only [u32BeBytes, List.foldl_cons, List.foldl_nil,
    ui8_ofNat_toNat ((n / 16777216) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 65536) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 256) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat (n % 256) (Nat.mod_lt _ (by decide))]
  omega

private theorem base256_step (k : Nat) : (k / 256) * 256 + k % 256 = k := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod k 256

private theorem u64BeBytes_foldl (n : Nat) (hn : n < 2 ^ 64) :
    (u64BeBytes n).foldl (fun (value : Nat) byte => value * 256 + byte.toNat) 0 = n := by
  have htop : n / 72057594037927936 < 256 := by
    have hmul : 72057594037927936 * 256 = 2 ^ 64 := rfl
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [hmul]; exact hn)
  have h7 : (n / 72057594037927936) % 256 = n / 72057594037927936 := Nat.mod_eq_of_lt htop
  have s7 : n / 72057594037927936 * 256 + n / 281474976710656 % 256 = n / 281474976710656 := by
    rw [show (72057594037927936 : Nat) = 281474976710656 * 256 from rfl, ← Nat.div_div_eq_div_mul]
    exact base256_step (n / 281474976710656)
  have s6 : n / 281474976710656 * 256 + n / 1099511627776 % 256 = n / 1099511627776 := by
    rw [show (281474976710656 : Nat) = 1099511627776 * 256 from rfl, ← Nat.div_div_eq_div_mul]
    exact base256_step (n / 1099511627776)
  have s5 : n / 1099511627776 * 256 + n / 4294967296 % 256 = n / 4294967296 := by
    rw [show (1099511627776 : Nat) = 4294967296 * 256 from rfl, ← Nat.div_div_eq_div_mul]
    exact base256_step (n / 4294967296)
  have s4 : n / 4294967296 * 256 + n / 16777216 % 256 = n / 16777216 := by
    rw [show (4294967296 : Nat) = 16777216 * 256 from rfl, ← Nat.div_div_eq_div_mul]
    exact base256_step (n / 16777216)
  have s3 : n / 16777216 * 256 + n / 65536 % 256 = n / 65536 := by
    rw [show (16777216 : Nat) = 65536 * 256 from rfl, ← Nat.div_div_eq_div_mul]
    exact base256_step (n / 65536)
  have s2 : n / 65536 * 256 + n / 256 % 256 = n / 256 := by
    rw [show (65536 : Nat) = 256 * 256 from rfl, ← Nat.div_div_eq_div_mul]
    exact base256_step (n / 256)
  have s1 : n / 256 * 256 + n % 256 = n := base256_step n
  simp only [u64BeBytes, List.foldl_cons, List.foldl_nil, h7,
    ui8_ofNat_toNat (n / 72057594037927936) htop,
    ui8_ofNat_toNat ((n / 281474976710656) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 1099511627776) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 4294967296) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 16777216) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 65536) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 256) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat (n % 256) (Nat.mod_lt _ (by decide)),
    Nat.zero_mul, Nat.zero_add, s7, s6, s5, s4, s3, s2, s1]

private theorem u64BeBytes_injective (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (heq : u64BeBytes a = u64BeBytes b) : a = b := by
  have h := congrArg (List.foldl (fun (v : Nat) (x : UInt8) => v * 256 + x.toNat) 0) heq
  rw [u64BeBytes_foldl a ha, u64BeBytes_foldl b hb] at h
  exact h

private theorem mod256_div_pow_mod2 (m k : Nat) (hk : k < 8) :
    (m % 256) / 2 ^ k % 2 = m / 2 ^ k % 2 := by
  have h256 : 256 = 2 ^ (8 - k) * 2 ^ k := by
    rw [← Nat.pow_add, show 8 - k + k = 8 by omega]
  have hdvd : 2 ∣ 2 ^ (8 - k) := by
    simpa using Nat.pow_dvd_pow 2 (show 1 ≤ 8 - k by omega)
  rw [h256, Nat.mod_mul_left_div_self, Nat.mod_mod_of_dvd _ hdvd]

private theorem ui8_msb_eq (x j : Nat) (hx : x < 256) (hj : j < 8) :
    (UInt8.ofNat x).toBitVec.getMsbD j = decide ((x / 2 ^ (7 - j)) % 2 = 1) := by
  simp only [BitVec.getMsbD, BitVec.getLsbD, show 8 - 1 - j = 7 - j by omega,
    hj, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  have hval : (UInt8.ofNat x).toBitVec.toNat = x := ui8_ofNat_toNat x hx
  rw [hval]

private theorem integerBits_big_32_eq_toBits (n : Nat) :
    Lynx.Term.Bitstring.integerBits (n : Int) 32 Bool.false =
      Lynx.Term.Bitstring.toBits ⟨(u32BeBytes n).toArray⟩ 0 := by
  apply List.ext_getElem
  · rw [Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.toBits_length_aligned]; rfl
  · intro i h1 _
    simp only [Lynx.Term.Bitstring.integerBits_length] at h1
    simp only [Lynx.Term.Bitstring.integerBits, Lynx.Term.Bitstring.toBits,
      List.getElem_map, List.getElem_range, Bool.false_eq_true, ↓reduceIte]
    have hidx : i / 8 < (ByteArray.mk (u32BeBytes n).toArray).size := by change i / 8 < 4; omega
    rw [getElem!_pos _ (i / 8) hidx, ← Int.natCast_shiftRight]
    have hmod : (((n >>> (32 - 1 - i) : Nat) : Int) % 2 == 1) =
        decide ((n / 2 ^ (31 - i)) % 2 = 1) := by
      rw [show 32 - 1 - i = 31 - i by omega, Nat.shiftRight_eq_div_pow]
      change ((Int.ofNat (n / 2 ^ (31 - i) % 2)) == Int.ofNat 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨Int.ofNat.inj, congrArg Int.ofNat⟩
    rw [hmod]
    have hq : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
    have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
    have hk : 7 - i % 8 < 8 := by omega
    rcases hq with hq | hq | hq | hq
    · have hpow : 31 - i = 24 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u32BeBytes, List.getElem_toArray, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (16777216 : Nat) = 2 ^ 24 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 31 - i = 16 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u32BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (65536 : Nat) = 2 ^ 16 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 31 - i = 8 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u32BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 31 - i = 7 - i % 8 := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u32BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk, hpow]

private theorem integerBits_big_64_eq_toBits (n : Nat) :
    Lynx.Term.Bitstring.integerBits (n : Int) 64 Bool.false =
      Lynx.Term.Bitstring.toBits ⟨(u64BeBytes n).toArray⟩ 0 := by
  apply List.ext_getElem
  · rw [Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.toBits_length_aligned]; rfl
  · intro i h1 _
    simp only [Lynx.Term.Bitstring.integerBits_length] at h1
    simp only [Lynx.Term.Bitstring.integerBits, Lynx.Term.Bitstring.toBits,
      List.getElem_map, List.getElem_range, Bool.false_eq_true, ↓reduceIte]
    have hidx : i / 8 < (ByteArray.mk (u64BeBytes n).toArray).size := by change i / 8 < 8; omega
    rw [getElem!_pos _ (i / 8) hidx, ← Int.natCast_shiftRight]
    have hmod : (((n >>> (64 - 1 - i) : Nat) : Int) % 2 == 1) =
        decide ((n / 2 ^ (63 - i)) % 2 = 1) := by
      rw [show 64 - 1 - i = 63 - i by omega, Nat.shiftRight_eq_div_pow]
      change ((Int.ofNat (n / 2 ^ (63 - i) % 2)) == Int.ofNat 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨Int.ofNat.inj, congrArg Int.ofNat⟩
    rw [hmod]
    have hq : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
        i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
    have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
    have hk : 7 - i % 8 < 8 := by omega
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq
    · have hpow : 63 - i = 56 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u64BeBytes, List.getElem_toArray, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (72057594037927936 : Nat) = 2 ^ 56 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 63 - i = 48 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u64BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (281474976710656 : Nat) = 2 ^ 48 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 63 - i = 40 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u64BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (1099511627776 : Nat) = 2 ^ 40 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 63 - i = 32 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u64BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (4294967296 : Nat) = 2 ^ 32 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 63 - i = 24 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u64BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (16777216 : Nat) = 2 ^ 24 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 63 - i = 16 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u64BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (65536 : Nat) = 2 ^ 16 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 63 - i = 8 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u64BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 63 - i = 7 - i % 8 := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u64BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk, hpow]

private theorem integerSegment_u32_big (n : Nat) :
    Lynx.Term.Bitstring.integerSegment (.integer n) (.integer 32) 1 Bool.false =
      .ok (bin (u32BeBytes n)) := by
  simp only [Lynx.Term.Bitstring.integerSegment, bin]
  change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (n : Int) 32 Bool.false)) = _
  rw [integerBits_big_32_eq_toBits, Lynx.Term.Bitstring.ofBits_toBits_aligned]

private theorem integerSegment_u32_1 :
    Lynx.Term.Bitstring.integerSegment (.integer 1) (.integer 32) 1 Bool.false =
      .ok (bin (u32BeBytes 1)) := rfl

private theorem integerSegment_u64_big (n : Nat) :
    Lynx.Term.Bitstring.integerSegment (.integer n) (.integer 64) 1 Bool.false =
      .ok (bin (u64BeBytes n)) := by
  simp only [Lynx.Term.Bitstring.integerSegment, bin]
  change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (n : Int) 64 Bool.false)) = _
  rw [integerBits_big_64_eq_toBits, Lynx.Term.Bitstring.ofBits_toBits_aligned]

private theorem matchBinary_prefix (bs : List UInt8) (n : Nat) (hle : n ≤ bs.length) :
    Lynx.Term.Bitstring.matchBinary (bin bs) (.integer n) 8 =
      some (bin (bs.take n), bin (bs.drop n)) := by
  have hsz : (ByteArray.mk bs.toArray).size = bs.length := by simp [ByteArray.size]
  have hbits : n * 8 ≤ Lynx.Term.Bitstring.bitSize ⟨bs.toArray⟩ 0 := by
    simp only [Lynx.Term.Bitstring.bitSize, hsz]
    by_cases h0 : bs.length = 0
    · omega
    · simp [h0]; omega
  simp [bin, Lynx.Term.Bitstring.matchBinary, hbits, show n * 8 / 8 = n by omega]

private theorem matchTail_aligned (bs : List UInt8) :
    Lynx.Term.Bitstring.matchTail (bin bs) (.atom "all") 8 = Bool.true := by
  simp only [bin, Lynx.Term.Bitstring.matchTail, Lynx.Term.Bitstring.bitSize]
  by_cases h : (ByteArray.mk bs.toArray).size = 0 <;> simp [h]

private theorem matchEnd_cons (b : UInt8) (rest : List UInt8) :
    Lynx.Term.Bitstring.matchEnd (bin (b :: rest)) = Bool.false := by
  simp only [bin, Lynx.Term.Bitstring.matchEnd, Lynx.Term.Bitstring.bitSize]
  have hsz : (ByteArray.mk (b :: rest).toArray).size = rest.length + 1 := by simp [ByteArray.size]
  simp [hsz]

private theorem matchInteger_byte_bin (b : UInt8) (bs : List UInt8) :
    Lynx.Term.Bitstring.matchInteger (bin (b :: bs)) (.integer 8) 1 Bool.false Bool.false =
      some (.integer b.toNat, bin bs) :=
  Lynx.Term.Bitstring.matchInteger_byte b bs (Lynx.Term.Bitstring.valid_aligned _)

private theorem nul_free_nil :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin []) = .ok Lynx.Term.true := by
  rw [Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1»]; rfl

private theorem nul_free_cons (b : UInt8) (rest : List UInt8) (hb : b.toNat ≠ 0) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin (b :: rest)) =
      Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin rest) := by
  rw [Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1»]
  have hmi := matchInteger_byte_bin b rest
  have hmt := matchTail_aligned rest
  cases hb' : b.toNat with
  | zero => exact absurd hb' hb
  | succ m =>
    simp only [hmi, hmt, matchEnd_cons, Lynx.Term.Bitstring.extract, hb']

private theorem nul_free_of_all_nonzero (bs : List UInt8) (h : ∀ b ∈ bs, b.toNat ≠ 0) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin bs) = .ok Lynx.Term.true := by
  induction bs with
  | nil => exact nul_free_nil
  | cons b rest ih =>
    rw [nul_free_cons b rest (h b (by simp))]
    exact ih (fun x hx => h x (by simp [hx]))

private theorem ascii_downcase_nil (acc : List UInt8) :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«ascii_downcase/2» (bin []) (bin acc) = .ok (bin acc) := by
  rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«ascii_downcase/2»]; rfl

private theorem ascii_downcase_cons_other (b : UInt8) (rest acc : List UInt8)
    (hlo : ¬ (65 ≤ b.toNat ∧ b.toNat ≤ 90)) :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«ascii_downcase/2» (bin (b :: rest)) (bin acc) =
      Elixir.Zeroconf.Bonjour.Machine.Mux.«ascii_downcase/2» (bin rest) (bin (acc ++ [b])) := by
  rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«ascii_downcase/2»]
  have hmi := matchInteger_byte_bin b rest
  have hmt := matchTail_aligned rest
  have hseg : Lynx.Term.Bitstring.integerSegment (.integer b.toNat) (.integer 8) 1 Bool.false = .ok (bin [b]) := by
    simp only [Lynx.Term.Bitstring.integerSegment, bin]
    change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (b.toNat : Int) 8 Bool.false)) = _
    have hbits : Lynx.Term.Bitstring.integerBits (b.toNat : Int) 8 Bool.false =
        Lynx.Term.Bitstring.toBits ⟨#[b]⟩ 0 := by
      apply List.ext_getElem
      · rw [Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.toBits_length_aligned]; rfl
      · intro i hi _
        simp only [Lynx.Term.Bitstring.integerBits_length] at hi
        simp only [Lynx.Term.Bitstring.integerBits, Lynx.Term.Bitstring.toBits,
          List.getElem_map, List.getElem_range, Bool.false_eq_true, ↓reduceIte]
        have hq : i / 8 = 0 := by omega
        have hr : i % 8 = i := Nat.mod_eq_of_lt hi
        have hidx : 0 < (ByteArray.mk #[b]).size := by simp [ByteArray.size]
        rw [hq, getElem!_pos _ 0 hidx, hr, ← Int.natCast_shiftRight]
        have hmod : (((b.toNat >>> (8 - 1 - i) : Nat) : Int) % 2 == 1) =
            decide ((b.toNat / 2 ^ (7 - i)) % 2 = 1) := by
          rw [show 8 - 1 - i = 7 - i by omega, Nat.shiftRight_eq_div_pow]
          change ((Int.ofNat (b.toNat / 2 ^ (7 - i) % 2)) == Int.ofNat 1) = _
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq, decide_eq_true_eq]
          exact ⟨Int.ofNat.inj, congrArg Int.ofNat⟩
        rw [hmod]
        simp only [ByteArray.getElem_eq_getElem_data, List.getElem_toArray, List.getElem_cons_zero,
          BitVec.getMsbD, BitVec.getLsbD, show 8 - 1 - i = 7 - i by omega, hi, decide_true, Bool.true_and,
          Nat.testBit_eq_decide_div_mod_eq, UInt8.toNat]
    rw [hbits, Lynx.Term.Bitstring.ofBits_toBits_aligned]
  by_cases h65 : (65 : Int) ≤ (b.toNat : Int)
  · have h90 : ¬ (b.toNat : Int) ≤ 90 := by omega
    simp [hmi, hmt, matchEnd_cons, Lynx.Term.Bitstring.extract, h65, h90,
      binarySegment_all_bin, hseg, Except.bind, append_bin]
  · simp [hmi, hmt, matchEnd_cons, Lynx.Term.Bitstring.extract, h65,
      binarySegment_all_bin, hseg, Except.bind, append_bin]

private theorem ascii_downcase_lower (bs acc : List UInt8)
    (h : ∀ b ∈ bs, ¬ (65 ≤ b.toNat ∧ b.toNat ≤ 90)) :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«ascii_downcase/2» (bin bs) (bin acc) =
      .ok (bin (acc ++ bs)) := by
  induction bs generalizing acc with
  | nil => simp [ascii_downcase_nil]
  | cons b rest ih =>
    rw [ascii_downcase_cons_other b rest acc (h b (by simp)),
      ih (acc ++ [b]) (fun x hx => h x (by simp [hx]))]
    simp [List.append_assoc]

private theorem wrap_and_take_header (opn fn rn : Nat) (ctx body : List UInt8)
    (ho : opn < 2 ^ 32) (hf : fn < 2 ^ 32) (hr : rn < 2 ^ 32)
    (hctx : ctx.length = 8) (hbody : body.length < 2 ^ 32) :
    let hdrBytes : List UInt8 :=
      u32BeBytes 1 ++ u32BeBytes body.length ++ u32BeBytes fn ++ u32BeBytes opn ++ ctx ++ u32BeBytes rn
    Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5»
      (.integer opn) (.integer fn) (bin ctx) (.integer rn) (bin body) =
      .ok (.tuple #[.atom "ok", bin (hdrBytes ++ body)]) ∧
    Elixir.Zeroconf.Bonjour.Wire.Header.«take/1» (bin (hdrBytes ++ body)) =
      .ok (.tuple #[.atom "ok",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "version", .integer 1),
          (.atom "datalen", .integer body.length),
          (.atom "ipc_flags", .integer fn),
          (.atom "op", .integer opn),
          (.atom "client_context", bin ctx),
          (.atom "reg_index", .integer rn)],
        bin body]) := by
  intro hdrBytes
  constructor
  · have hctx_seg := binarySegment_exact8 ctx hctx
    have hdmax : (body.length : Int) ≤ 4294967295 := by omega
    have hfmax : (fn : Int) ≤ 4294967295 := by omega
    have homax : (opn : Int) ≤ 4294967295 := by omega
    have hrmax : (rn : Int) ≤ 4294967295 := by omega
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5»,
      Elixir.Zeroconf.Bonjour.Wire.Header.«version/0»,
      Elixir.Zeroconf.Bonjour.Wire.Header.«encode/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin, byte_size_bin,
      hctx, hdmax, hfmax, homax, hrmax, integerSegment_u32_1, integerSegment_u32_big, hctx_seg,
      binarySegment_all_bin, append_bin, Except.bind, hdrBytes, List.append_assoc]
  · let s4 : List UInt8 := u32BeBytes rn ++ body
    let s3 : List UInt8 := ctx ++ s4
    let s2 : List UInt8 := u32BeBytes opn ++ s3
    let s1 : List UInt8 := u32BeBytes fn ++ s2
    let s0 : List UInt8 := u32BeBytes body.length ++ s1
    let joined : List UInt8 := u32BeBytes 1 ++ s0
    have hjoin : hdrBytes ++ body = joined := by
      simp [hdrBytes, joined, s0, s1, s2, s3, s4, List.append_assoc]
    rw [hjoin]
    have hnot_lt28 : ¬ (joined.length : Int) < 28 := by
      simp [joined, s0, s1, s2, s3, s4, u32BeBytes, hctx]; omega
    have hmi0 : Lynx.Term.Bitstring.matchInteger (bin joined) (.integer 32) 1 Bool.false Bool.false =
        some (.integer 1, bin s0) := by
      have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes 1) s0 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
      rw [u32BeBytes_foldl 1 (by decide)] at h; exact h
    have hmi1 : Lynx.Term.Bitstring.matchInteger (bin s0) (.integer 32) 1 Bool.false Bool.false =
        some (.integer body.length, bin s1) := by
      have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes body.length) s1 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
      rw [u32BeBytes_foldl body.length hbody] at h; exact h
    have hmi2 : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 32) 1 Bool.false Bool.false =
        some (.integer fn, bin s2) := by
      have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes fn) s2 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
      rw [u32BeBytes_foldl fn hf] at h; exact h
    have hmi3 : Lynx.Term.Bitstring.matchInteger (bin s2) (.integer 32) 1 Bool.false Bool.false =
        some (.integer opn, bin s3) := by
      have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes opn) s3 (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
      rw [u32BeBytes_foldl opn ho] at h; exact h
    have hmb : Lynx.Term.Bitstring.matchBinary (bin s3) (.integer 8) 8 = some (bin ctx, bin s4) := by
      have h := matchBinary_prefix s3 8 (by simp [s3, hctx])
      have ht : s3.take 8 = ctx := by
        rw [show s3 = ctx ++ s4 from rfl, List.take_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
      have hd' : s3.drop 8 = s4 := by
        rw [show s3 = ctx ++ s4 from rfl, List.drop_append_of_le_length (by omega),
          List.drop_eq_nil_of_le (by omega), List.nil_append]
      rw [ht, hd'] at h; exact h
    have hmi4 : Lynx.Term.Bitstring.matchInteger (bin s4) (.integer 32) 1 Bool.false Bool.false =
        some (.integer rn, bin body) := by
      have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes rn) body (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
      rw [u32BeBytes_foldl rn hr] at h; exact h
    simp [Elixir.Zeroconf.Bonjour.Wire.Header.«take/1»,
      is_binary_bin, byte_size_bin, hnot_lt28,
      hmi0, hmi1, hmi2, hmi3, hmb, hmi4, matchTail_aligned, Lynx.Term.Bitstring.extract]

private theorem bin_ne_of_u64_ne (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    Erlang.erlang.«=/=/2» (bin (u64BeBytes a)) (bin (u64BeBytes b)) = .ok Lynx.Term.true := by
  have hba : (ByteArray.mk (u64BeBytes a).toArray) ≠ (ByteArray.mk (u64BeBytes b).toArray) := by
    intro heq
    apply hne
    apply u64BeBytes_injective a b ha hb
    have := congrArg (fun x : ByteArray => x.data.toList) heq
    simpa using this
  have hne_term : bin (u64BeBytes a) ≠ bin (u64BeBytes b) := by
    intro h; apply hba; injection h
  have hcmp :
      Lynx.Term.compareExact ((bin (u64BeBytes a)).fuel (bin (u64BeBytes b)))
        (bin (u64BeBytes a)) (bin (u64BeBytes b)) ≠ .eq := by
    intro heq
    apply hne_term
    exact Lynx.Term.eq_of_canonical (Lynx.Term.Canonical.bitstring _ _ _)
      (Lynx.Term.Canonical.bitstring _ _ _) heq
  simp [Erlang.erlang.«=/=/2», hcmp]

private theorem validate_ipc_flags_4_nil :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«validate_ipc_flags/2» (.integer 4) (.atom "nil") =
      .ok (.atom "ok") := rfl

private theorem validate_ipc_flags_0_nil :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«validate_ipc_flags/2» (.integer 0) (.atom "nil") =
      .ok (.atom "ok") := rfl

private def httpTcpBytes : List UInt8 := [95, 104, 116, 116, 112, 46, 95, 116, 99, 112]
private def localBytes : List UInt8 := [108, 111, 99, 97, 108]
private def appBytes : List UInt8 := [65, 112, 112]
private def sharedBytes : List UInt8 := [115, 104, 97, 114, 101, 100]
private def sharedLocalDotBytes : List UInt8 := [115, 104, 97, 114, 101, 100, 46, 108, 111, 99, 97, 108, 46]
private def sharedLocalLabels : Lynx.Term := Lynx.Term.list [bin sharedBytes, bin localBytes]
private def aliasBytes : List UInt8 := [97, 108, 105, 97, 115]
private def aliasLocalDotBytes : List UInt8 := [97, 108, 105, 97, 115, 46, 108, 111, 99, 97, 108, 46]
private def escapedAliasLocalDotBytes : List UInt8 :=
  [92, 48, 57, 55, 108, 105, 97, 115, 46, 108, 111, 99, 97, 108, 46]
private def aliasLocalLabels : Lynx.Term := Lynx.Term.list [bin aliasBytes, bin localBytes]
private def dupBytes : List UInt8 := [100, 117, 112]
private def dupLocalDotBytes : List UInt8 := [100, 117, 112, 46, 108, 111, 99, 97, 108, 46]
private def dupLocalLabels : Lynx.Term := Lynx.Term.list [bin dupBytes, bin localBytes]
private def hostLocalDotBytes : List UInt8 := [104, 111, 115, 116, 46, 108, 111, 99, 97, 108, 46]

private theorem nf_httpTcp :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin httpTcpBytes) = .ok Lynx.Term.true :=
  nul_free_of_all_nonzero httpTcpBytes (by decide)

private theorem nf_local :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin localBytes) = .ok Lynx.Term.true :=
  nul_free_of_all_nonzero localBytes (by decide)

private theorem nf_app :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin appBytes) = .ok Lynx.Term.true :=
  nul_free_of_all_nonzero appBytes (by decide)

private theorem nf_sharedLocalDot :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin sharedLocalDotBytes) = .ok Lynx.Term.true :=
  nul_free_of_all_nonzero sharedLocalDotBytes (by decide)

private theorem nf_aliasLocalDot :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin aliasLocalDotBytes) = .ok Lynx.Term.true :=
  nul_free_of_all_nonzero aliasLocalDotBytes (by decide)

private theorem nf_dupLocalDot :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin dupLocalDotBytes) = .ok Lynx.Term.true :=
  nul_free_of_all_nonzero dupLocalDotBytes (by decide)

private theorem nf_hostLocalDot :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin hostLocalDotBytes) = .ok Lynx.Term.true :=
  nul_free_of_all_nonzero hostLocalDotBytes (by decide)

private theorem integerSegment_u64_1 :
    Lynx.Term.Bitstring.integerSegment (.integer 1) (.integer 64) 1 Bool.false =
      .ok (bin [0, 0, 0, 0, 0, 0, 0, 1]) := rfl

private theorem integerSegment_u64_2 :
    Lynx.Term.Bitstring.integerSegment (.integer 2) (.integer 64) 1 Bool.false =
      .ok (bin [0, 0, 0, 0, 0, 0, 0, 2]) := rfl

private theorem integerSegment_u8_byte (b : UInt8) :
    Lynx.Term.Bitstring.integerSegment (.integer b.toNat) (.integer 8) 1 Bool.false =
      .ok (bin [b]) := by
  simp only [Lynx.Term.Bitstring.integerSegment, bin]
  change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (b.toNat : Int) 8 Bool.false)) = _
  have hbits : Lynx.Term.Bitstring.integerBits (b.toNat : Int) 8 Bool.false =
      Lynx.Term.Bitstring.toBits ⟨#[b]⟩ 0 := by
    apply List.ext_getElem
    · rw [Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.toBits_length_aligned]; rfl
    · intro i hi _
      simp only [Lynx.Term.Bitstring.integerBits_length] at hi
      simp only [Lynx.Term.Bitstring.integerBits, Lynx.Term.Bitstring.toBits,
        List.getElem_map, List.getElem_range, Bool.false_eq_true, ↓reduceIte]
      have hq : i / 8 = 0 := by omega
      have hr : i % 8 = i := Nat.mod_eq_of_lt hi
      have hidx : 0 < (ByteArray.mk #[b]).size := by simp [ByteArray.size]
      rw [hq, getElem!_pos _ 0 hidx, hr, ← Int.natCast_shiftRight]
      have hmod : (((b.toNat >>> (8 - 1 - i) : Nat) : Int) % 2 == 1) =
          decide ((b.toNat / 2 ^ (7 - i)) % 2 = 1) := by
        rw [show 8 - 1 - i = 7 - i by omega, Nat.shiftRight_eq_div_pow]
        change ((Int.ofNat (b.toNat / 2 ^ (7 - i) % 2)) == Int.ofNat 1) = _
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, decide_eq_true_eq]
        exact ⟨Int.ofNat.inj, congrArg Int.ofNat⟩
      rw [hmod]
      simp only [ByteArray.getElem_eq_getElem_data, List.getElem_toArray, List.getElem_cons_zero,
        BitVec.getMsbD, BitVec.getLsbD, show 8 - 1 - i = 7 - i by omega, hi, decide_true, Bool.true_and,
        Nat.testBit_eq_decide_div_mod_eq, UInt8.toNat]
  rw [hbits, Lynx.Term.Bitstring.ofBits_toBits_aligned]

private theorem split_nil_empty (labels : Lynx.Term) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3» (bin []) (bin []) labels =
      (do let r ← Erlang.lists.«reverse/1» labels; pure (.tuple #[.atom "ok", r])) := by
  rw [Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3»]; rfl

private theorem split_dot_nonempty (rest : List UInt8) (c : UInt8) (cs : List UInt8) (labels : Lynx.Term) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3» (bin ((46 : UInt8) :: rest)) (bin (c :: cs)) labels =
      Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3» (bin rest) (bin []) (.cons (bin (c :: cs)) labels) := by
  rw [Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3»]
  have hmi := matchInteger_byte_bin 46 rest
  have hmt := matchTail_aligned rest
  simp only [hmi, hmt, matchEnd_cons, Lynx.Term.Bitstring.extract]
  rfl

private theorem split_plain_byte (b : UInt8) (rest cur : List UInt8) (labels : Lynx.Term)
    (hb46 : b.toNat ≠ 46) (hb92 : b.toNat ≠ 92) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3» (bin (b :: rest)) (bin cur) labels =
      Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3» (bin rest) (bin (cur ++ [b])) labels := by
  rw [Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3»]
  have hmi := matchInteger_byte_bin b rest
  have hmt := matchTail_aligned rest
  have h46 : (b.toNat : Int) ≠ 46 := by omega
  have h92 : (b.toNat : Int) ≠ 92 := by omega
  simp [hmi, hmt, matchEnd_cons, Lynx.Term.Bitstring.extract, h46, h92,
    binarySegment_all_bin, integerSegment_u8_byte, append_bin, Except.bind]
  cases cur <;> rfl

private theorem split_plain_bytes (bs rest cur : List UInt8) (labels : Lynx.Term)
    (h : ∀ b ∈ bs, b.toNat ≠ 46 ∧ b.toNat ≠ 92) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3» (bin (bs ++ rest)) (bin cur) labels =
      Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3» (bin rest) (bin (cur ++ bs)) labels := by
  induction bs generalizing cur with
  | nil => simp
  | cons b tl ih =>
    have hb := h b (by simp)
    rw [List.cons_append, split_plain_byte b (tl ++ rest) cur labels hb.1 hb.2,
      ih (cur ++ [b]) (fun x hx => h x (by simp [hx]))]
    simp [List.append_assoc]

private theorem split_escaped_097 (rest cur : List UInt8) (labels : Lynx.Term) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3»
      (bin ((92 : UInt8) :: (48 : UInt8) :: (57 : UInt8) :: (55 : UInt8) :: rest)) (bin cur) labels =
      Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3» (bin rest) (bin (cur ++ [(97 : UInt8)])) labels := by
  have htake : Elixir.Zeroconf.Bonjour.Wire.Frame.«take_escaped_byte/1»
      (bin ((48 : UInt8) :: (57 : UInt8) :: (55 : UInt8) :: rest)) =
      .ok (.tuple #[.atom "ok", .integer 97, bin rest]) := by
    have h1 := matchInteger_byte_bin 48 ((57 : UInt8) :: (55 : UInt8) :: rest)
    have h2 := matchInteger_byte_bin 57 ((55 : UInt8) :: rest)
    have h3 := matchInteger_byte_bin 55 rest
    have hmt := matchTail_aligned rest
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«take_escaped_byte/1»,
      h1, h2, h3, hmt, Lynx.Term.Bitstring.extract]
  rw [Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3»]
  have hmi := matchInteger_byte_bin 92 ((48 : UInt8) :: (57 : UInt8) :: (55 : UInt8) :: rest)
  have hmt := matchTail_aligned ((48 : UInt8) :: (57 : UInt8) :: (55 : UInt8) :: rest)
  have hseg97 : Lynx.Term.Bitstring.integerSegment (.integer 97) (.integer 8) 1 Bool.false =
      .ok (bin [(97 : UInt8)]) := rfl
  simp [hmi, hmt, matchEnd_cons, Lynx.Term.Bitstring.extract, htake,
    binarySegment_all_bin, hseg97, append_bin, Except.bind]
  cases cur <;> rfl

private theorem downcase_labels_two (a b : List UInt8)
    (ha : ∀ x ∈ a, ¬ (65 ≤ x.toNat ∧ x.toNat ≤ 90))
    (hb : ∀ x ∈ b, ¬ (65 ≤ x.toNat ∧ x.toNat ≤ 90)) :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«downcase_labels/1» (Lynx.Term.list [bin a, bin b]) =
      .ok (Lynx.Term.list [bin a, bin b]) := by
  have ha' : Elixir.Zeroconf.Bonjour.Machine.Mux.«ascii_downcase/2» (bin a) (bin []) = .ok (bin a) := by
    simpa using ascii_downcase_lower a [] ha
  have hb' : Elixir.Zeroconf.Bonjour.Machine.Mux.«ascii_downcase/2» (bin b) (bin []) = .ok (bin b) := by
    simpa using ascii_downcase_lower b [] hb
  rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«downcase_labels/1»]
  simp only [Lynx.Term.list]
  rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«downcase_labels/1»]
  rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«downcase_labels/1»]
  simp [bin] at ha' hb' ⊢
  simp [ha', hb']

private theorem norm_sharedLocal :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«normalize_dns_name/1»
      (.bitstring ⟨#[115, 104, 97, 114, 101, 100, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
      .ok (.tuple #[.atom "ok", sharedLocalLabels]) := by
  have hsp : Elixir.Zeroconf.Bonjour.Wire.Frame.«split_escaped_fullname/1» (bin sharedLocalDotBytes) =
      .ok (.tuple #[.atom "ok", sharedLocalLabels]) := by
    have hstep : Elixir.Zeroconf.Bonjour.Wire.Frame.«split_escaped_fullname/1» (bin sharedLocalDotBytes) =
        Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3»
          (bin (sharedBytes ++ (46 : UInt8) :: (localBytes ++ [(46 : UInt8)]))) (bin []) .nil := by
      simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«split_escaped_fullname/1», bin,
        sharedLocalDotBytes, sharedBytes, localBytes]
    rw [hstep]
    rw [split_plain_bytes sharedBytes _ [] .nil (by decide)]
    simp only [List.nil_append]
    dsimp only [sharedBytes]
    rw [split_dot_nonempty (localBytes ++ [(46 : UInt8)]) 115 [104, 97, 114, 101, 100] .nil]
    rw [split_plain_bytes localBytes [(46 : UInt8)] [] _ (by decide)]
    simp only [List.nil_append]
    dsimp only [localBytes]
    rw [split_dot_nonempty [] 108 [111, 99, 97, 108] _]
    rw [split_nil_empty]
    rfl
  rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«normalize_dns_name/1»]
  change (do let x ← Elixir.Zeroconf.Bonjour.Wire.Frame.«split_escaped_fullname/1» (bin sharedLocalDotBytes); _) = _
  rw [hsp]
  simp only [bind, Except.bind, pure, Except.pure, sharedLocalLabels,
    downcase_labels_two sharedBytes localBytes (by decide) (by decide)]

private theorem norm_aliasLocal :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«normalize_dns_name/1»
      (.bitstring ⟨#[97, 108, 105, 97, 115, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
      .ok (.tuple #[.atom "ok", aliasLocalLabels]) := by
  have hsp : Elixir.Zeroconf.Bonjour.Wire.Frame.«split_escaped_fullname/1» (bin aliasLocalDotBytes) =
      .ok (.tuple #[.atom "ok", aliasLocalLabels]) := by
    have hstep : Elixir.Zeroconf.Bonjour.Wire.Frame.«split_escaped_fullname/1» (bin aliasLocalDotBytes) =
        Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3»
          (bin (aliasBytes ++ (46 : UInt8) :: (localBytes ++ [(46 : UInt8)]))) (bin []) .nil := by
      simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«split_escaped_fullname/1», bin,
        aliasLocalDotBytes, aliasBytes, localBytes]
    rw [hstep]
    rw [split_plain_bytes aliasBytes _ [] .nil (by decide)]
    simp only [List.nil_append]
    dsimp only [aliasBytes]
    rw [split_dot_nonempty (localBytes ++ [(46 : UInt8)]) 97 [108, 105, 97, 115] .nil]
    rw [split_plain_bytes localBytes [(46 : UInt8)] [] _ (by decide)]
    simp only [List.nil_append]
    dsimp only [localBytes]
    rw [split_dot_nonempty [] 108 [111, 99, 97, 108] _]
    rw [split_nil_empty]
    rfl
  rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«normalize_dns_name/1»]
  change (do let x ← Elixir.Zeroconf.Bonjour.Wire.Frame.«split_escaped_fullname/1» (bin aliasLocalDotBytes); _) = _
  rw [hsp]
  simp only [bind, Except.bind, pure, Except.pure, aliasLocalLabels,
    downcase_labels_two aliasBytes localBytes (by decide) (by decide)]

private theorem norm_escapedAliasLocal :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«normalize_dns_name/1»
      (.bitstring ⟨#[92, 48, 57, 55, 108, 105, 97, 115, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
      .ok (.tuple #[.atom "ok", aliasLocalLabels]) := by
  have hsp : Elixir.Zeroconf.Bonjour.Wire.Frame.«split_escaped_fullname/1» (bin escapedAliasLocalDotBytes) =
      .ok (.tuple #[.atom "ok", aliasLocalLabels]) := by
    have hstep : Elixir.Zeroconf.Bonjour.Wire.Frame.«split_escaped_fullname/1» (bin escapedAliasLocalDotBytes) =
        Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3»
          (bin ((92 : UInt8) :: (48 : UInt8) :: (57 : UInt8) :: (55 : UInt8) ::
            ([108, 105, 97, 115] ++ (46 : UInt8) :: (localBytes ++ [(46 : UInt8)])))) (bin []) .nil := by
      simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«split_escaped_fullname/1», bin,
        escapedAliasLocalDotBytes, localBytes]
    rw [hstep]
    rw [split_escaped_097]
    rw [split_plain_bytes [108, 105, 97, 115] _ _ .nil (by decide)]
    simp only [List.nil_append, List.cons_append]
    rw [split_dot_nonempty (localBytes ++ [(46 : UInt8)]) 97 [108, 105, 97, 115] .nil]
    rw [split_plain_bytes localBytes [(46 : UInt8)] [] _ (by decide)]
    simp only [List.nil_append]
    dsimp only [localBytes]
    rw [split_dot_nonempty [] 108 [111, 99, 97, 108] _]
    rw [split_nil_empty]
    rfl
  rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«normalize_dns_name/1»]
  change (do let x ← Elixir.Zeroconf.Bonjour.Wire.Frame.«split_escaped_fullname/1» (bin escapedAliasLocalDotBytes); _) = _
  rw [hsp]
  simp only [bind, Except.bind, pure, Except.pure, aliasLocalLabels,
    downcase_labels_two aliasBytes localBytes (by decide) (by decide)]

private theorem norm_dupLocal :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«normalize_dns_name/1»
      (.bitstring ⟨#[100, 117, 112, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
      .ok (.tuple #[.atom "ok", dupLocalLabels]) := by
  have hsp : Elixir.Zeroconf.Bonjour.Wire.Frame.«split_escaped_fullname/1» (bin dupLocalDotBytes) =
      .ok (.tuple #[.atom "ok", dupLocalLabels]) := by
    have hstep : Elixir.Zeroconf.Bonjour.Wire.Frame.«split_escaped_fullname/1» (bin dupLocalDotBytes) =
        Elixir.Zeroconf.Bonjour.Wire.Frame.«do_split_fullname/3»
          (bin (dupBytes ++ (46 : UInt8) :: (localBytes ++ [(46 : UInt8)]))) (bin []) .nil := by
      simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«split_escaped_fullname/1», bin,
        dupLocalDotBytes, dupBytes, localBytes]
    rw [hstep]
    rw [split_plain_bytes dupBytes _ [] .nil (by decide)]
    simp only [List.nil_append]
    dsimp only [dupBytes]
    rw [split_dot_nonempty (localBytes ++ [(46 : UInt8)]) 100 [117, 112] .nil]
    rw [split_plain_bytes localBytes [(46 : UInt8)] [] _ (by decide)]
    simp only [List.nil_append]
    dsimp only [localBytes]
    rw [split_dot_nonempty [] 108 [111, 99, 97, 108] _]
    rw [split_nil_empty]
    rfl
  rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«normalize_dns_name/1»]
  change (do let x ← Elixir.Zeroconf.Bonjour.Wire.Frame.«split_escaped_fullname/1» (bin dupLocalDotBytes); _) = _
  rw [hsp]
  simp only [bind, Except.bind, pure, Except.pure, dupLocalLabels,
    downcase_labels_two dupBytes localBytes (by decide) (by decide)]

private theorem enc_conn_payload :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1» (.atom "connection") =
      .ok (.tuple #[.atom "ok", .integer 1,
        .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)]) := rfl

private theorem enc_cancel_payload :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1» (.atom "cancel") =
      .ok (.tuple #[.atom "ok", .integer 63, bin []]) := rfl

private def browseBody : List UInt8 :=
  [0, 0, 64, 0, 0, 0, 0, 0, 95, 104, 116, 116, 112, 46, 95, 116, 99, 112, 0, 108, 111, 99, 97, 108, 0]

private theorem enc_browse_payload :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
      (.tuple #[.atom "browse", .map [
        (.atom "domain", .bitstring ⟨#[108, 111, 99, 97, 108]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "flags", .integer 16384),
        (.atom "interface_index", .integer 0),
        (.atom "regtype", .bitstring ⟨#[95, 104, 116, 116, 112, 46, 95, 116, 99, 112]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))]]) =
    .ok (.tuple #[.atom "ok", .integer 6, bin browseBody]) := by
  have h1 : Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1»
      (.bitstring ⟨#[95, 104, 116, 116, 112, 46, 95, 116, 99, 112]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok Lynx.Term.true := nf_httpTcp
  have h2 : Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1»
      (.bitstring ⟨#[108, 111, 99, 97, 108]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok Lynx.Term.true := nf_local
  simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
    Lynx.Term.getMapKeys, h1, h2]
  rfl

private def sharedRecBody : List UInt8 :=
  [0, 0, 0, 16, 0, 0, 0, 0, 115, 104, 97, 114, 101, 100, 46, 108, 111, 99, 97, 108, 46, 0, 0, 1, 0, 1, 0, 4, 10, 0, 0, 1, 0, 0, 0, 120]

private theorem enc_shared_rec_payload :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
      (.tuple #[.atom "reg_record", .map [
        (.atom "flags", .integer 16),
        (.atom "interface_index", .integer 0),
        (.atom "fullname", .bitstring ⟨#[115, 104, 97, 114, 101, 100, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "rr_type", .integer 1),
        (.atom "rr_class", .integer 1),
        (.atom "rdata", .bitstring ⟨#[10, 0, 0, 1]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "ttl", .integer 120)]]) =
    .ok (.tuple #[.atom "ok", .integer 2, bin sharedRecBody]) := by
  have h1 : Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1»
      (.bitstring ⟨#[115, 104, 97, 114, 101, 100, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok Lynx.Term.true := nf_sharedLocalDot
  simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
    Lynx.Term.getMapKeys, h1]
  rfl

private def dupRecBody : List UInt8 :=
  [0, 0, 0, 32, 0, 0, 0, 0, 100, 117, 112, 46, 108, 111, 99, 97, 108, 46, 0, 0, 1, 0, 1, 0, 4, 10, 0, 0, 1, 0, 0, 0, 60]

private theorem enc_dup_rec_payload :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
      (.tuple #[.atom "reg_record", .map [
        (.atom "flags", .integer 32),
        (.atom "interface_index", .integer 0),
        (.atom "fullname", .bitstring ⟨#[100, 117, 112, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "rr_type", .integer 1),
        (.atom "rr_class", .integer 1),
        (.atom "rdata", .bitstring ⟨#[10, 0, 0, 1]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "ttl", .integer 60)]]) =
    .ok (.tuple #[.atom "ok", .integer 2, bin dupRecBody]) := by
  have h1 : Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1»
      (.bitstring ⟨#[100, 117, 112, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok Lynx.Term.true := nf_dupLocalDot
  simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
    Lynx.Term.getMapKeys, h1]
  rfl

private def addrinfoBody : List UInt8 :=
  [0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 3, 104, 111, 115, 116, 46, 108, 111, 99, 97, 108, 46, 0]

private theorem enc_addrinfo_payload :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
      (.tuple #[.atom "addrinfo", .map [
        (.atom "flags", .integer 16384),
        (.atom "hostname", .bitstring ⟨#[104, 111, 115, 116, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "interface_index", .integer 0),
        (.atom "protocol", .integer 3)]]) =
    .ok (.tuple #[.atom "ok", .integer 15, bin addrinfoBody]) := by
  have h1 : Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1»
      (.bitstring ⟨#[104, 111, 115, 116, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok Lynx.Term.true := nf_hostLocalDot
  simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
    Lynx.Term.getMapKeys, h1]
  rfl

private def regServiceBody : List UInt8 :=
  [0, 0, 64, 0, 0, 0, 0, 0, 65, 112, 112, 0, 95, 104, 116, 116, 112, 46, 95, 116, 99, 112, 0,
   108, 111, 99, 97, 108, 0, 0, 15, 160, 0, 1, 0]

private theorem enc_reg_service_payload :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
      (.tuple #[.atom "reg_service", .map [
        (.atom "domain", .bitstring ⟨#[108, 111, 99, 97, 108]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "flags", .integer 16384),
        (.atom "host", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "interface_index", .integer 0),
        (.atom "name", .bitstring ⟨#[65, 112, 112]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "port", .integer 4000),
        (.atom "regtype", .bitstring ⟨#[95, 104, 116, 116, 112, 46, 95, 116, 99, 112]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "txt_record", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))]]) =
    .ok (.tuple #[.atom "ok", .integer 5, bin regServiceBody]) := by
  have h1 : Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1»
      (.bitstring ⟨#[65, 112, 112]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok Lynx.Term.true := nf_app
  have h2 : Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1»
      (.bitstring ⟨#[95, 104, 116, 116, 112, 46, 95, 116, 99, 112]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok Lynx.Term.true := nf_httpTcp
  have h3 : Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1»
      (.bitstring ⟨#[108, 111, 99, 97, 108]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok Lynx.Term.true := nf_local
  have h4 : Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1»
      (.bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok Lynx.Term.true := nul_free_nil
  simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«normalize_txt/1»,
    Lynx.Term.getMapKeys, h1, h2, h3, h4]
  rfl

private def addRecBody : List UInt8 :=
  [0, 0, 0, 0, 0, 16, 0, 2, 1, 120, 0, 0, 0, 60]

private theorem enc_add_rec_payload :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
      (.tuple #[.atom "add_record", .map [
        (.atom "flags", .integer 0),
        (.atom "rdata", .bitstring ⟨#[1, 120]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "rr_type", .integer 16),
        (.atom "ttl", .integer 60)]]) =
    .ok (.tuple #[.atom "ok", .integer 10, bin addRecBody]) := rfl

private theorem drop_children_nil (records refs : Lynx.Term) :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«drop_children/3» .nil records refs =
      .ok (.tuple #[records, refs]) := by
  rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«drop_children/3»]; rfl

private theorem delete_child_0 (ref : Lynx.Term) :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_child/2»
      (Lynx.Term.list [.tuple #[.integer 0, ref]]) (.integer 0) = .ok .nil := by
  rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_child/2»]
  simp only [Lynx.Term.list, Erlang.erlang.«=:=/2»]
  rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_child/2»]; rfl

private theorem delete_child_1 (ref : Lynx.Term) :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_child/2»
      (Lynx.Term.list [.tuple #[.integer 1, ref]]) (.integer 1) = .ok .nil := by
  rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_child/2»]
  simp only [Lynx.Term.list, Erlang.erlang.«=:=/2»]
  rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_child/2»]; rfl

private theorem zero_eq_nil_false :
    Erlang.erlang.«==/2» (.integer 0) (.atom "nil") = .ok (.atom "false") := rfl

private theorem wrap_conn_frame :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 1) (.integer 0)
      (.bitstring ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
      (.integer 0)
      (.bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
    .ok (.tuple #[.atom "ok",
      bin [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]) := rfl

private theorem valid_scope_16 :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«valid_record_scope_flags?/1» (.integer 16) =
      .ok Lynx.Term.true := rfl

private theorem valid_scope_32 :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«valid_record_scope_flags?/1» (.integer 32) =
      .ok Lynx.Term.true := rfl

private theorem unique_flag_16 :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«unique_record_flag?/1» (.integer 16) =
      .ok (.atom "false") := rfl

private theorem unique_flag_32 :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«unique_record_flag?/1» (.integer 32) =
      .ok Lynx.Term.true := rfl

private theorem prep_browse_shared :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«prepare_shared_request/1»
      (.tuple #[.atom "browse", .map [
        (.atom "domain", .bitstring ⟨#[108, 111, 99, 97, 108]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "flags", .integer 0),
        (.atom "interface_index", .integer 0),
        (.atom "regtype", .bitstring ⟨#[95, 104, 116, 116, 112, 46, 95, 116, 99, 112]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))]]) =
    .ok (.tuple #[.atom "ok", .atom "browse",
      .tuple #[.atom "browse", .map [
        (.atom "domain", .bitstring ⟨#[108, 111, 99, 97, 108]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "flags", .integer 16384),
        (.atom "interface_index", .integer 0),
        (.atom "regtype", .bitstring ⟨#[95, 104, 116, 116, 112, 46, 95, 116, 99, 112]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))]]]) := rfl

private theorem prep_addrinfo_shared :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«prepare_shared_request/1»
      (.tuple #[.atom "addrinfo", .map [
        (.atom "flags", .integer 0),
        (.atom "hostname", .bitstring ⟨#[104, 111, 115, 116, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "interface_index", .integer 0),
        (.atom "protocol", .integer 3)]]) =
    .ok (.tuple #[.atom "ok", .atom "addrinfo",
      .tuple #[.atom "addrinfo", .map [
        (.atom "flags", .integer 16384),
        (.atom "hostname", .bitstring ⟨#[104, 111, 115, 116, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "interface_index", .integer 0),
        (.atom "protocol", .integer 3)]]]) := rfl

private theorem prep_reg_service_shared :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«prepare_shared_request/1»
      (.tuple #[.atom "reg_service", .map [
        (.atom "domain", .bitstring ⟨#[108, 111, 99, 97, 108]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "flags", .integer 0),
        (.atom "host", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "interface_index", .integer 0),
        (.atom "name", .bitstring ⟨#[65, 112, 112]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "port", .integer 4000),
        (.atom "regtype", .bitstring ⟨#[95, 104, 116, 116, 112, 46, 95, 116, 99, 112]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "txt_record", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))]]) =
    .ok (.tuple #[.atom "ok", .atom "reg_service",
      .tuple #[.atom "reg_service", .map [
        (.atom "domain", .bitstring ⟨#[108, 111, 99, 97, 108]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "flags", .integer 16384),
        (.atom "host", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "interface_index", .integer 0),
        (.atom "name", .bitstring ⟨#[65, 112, 112]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "port", .integer 4000),
        (.atom "regtype", .bitstring ⟨#[95, 104, 116, 116, 112, 46, 95, 116, 99, 112]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "txt_record", .bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))]]]) := rfl

private theorem list_append_nil_left (xs : Lynx.Term) :
    Erlang.erlang.«++/2» .nil xs = .ok xs := rfl

private theorem list_append_singleton_nil (x : Lynx.Term) :
    Erlang.erlang.«++/2» (.cons x .nil) .nil = .ok (.cons x .nil) := rfl

private theorem cmp_ctx2_ctx1 :
    Lynx.Term.compareExact ((bin [0, 0, 0, 0, 0, 0, 0, 2]).fuel (bin [0, 0, 0, 0, 0, 0, 0, 1]))
      (bin [0, 0, 0, 0, 0, 0, 0, 2]) (bin [0, 0, 0, 0, 0, 0, 0, 1]) ≠ .eq := by
  intro h
  have heq := Lynx.Term.eq_of_canonical (.bitstring _ _ _) (.bitstring _ _ _) h
  have hba : ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 2] = ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 1] := by
    injection heq
  have := congrArg (fun b => b.data.toList) hba
  simp at this

private theorem cmp_ctx1_ctx2 :
    Lynx.Term.compareExact ((bin [0, 0, 0, 0, 0, 0, 0, 1]).fuel (bin [0, 0, 0, 0, 0, 0, 0, 2]))
      (bin [0, 0, 0, 0, 0, 0, 0, 1]) (bin [0, 0, 0, 0, 0, 0, 0, 2]) ≠ .eq := by
  intro h
  have heq := Lynx.Term.eq_of_canonical (.bitstring _ _ _) (.bitstring _ _ _) h
  have hba : ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 1] = ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 2] := by
    injection heq
  have := congrArg (fun b => b.data.toList) hba
  simp at this

private theorem error_reason_total (ez : Int) :
    ∃ r : Lynx.Term,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1» (.integer ez) = .ok r := by
  by_cases c0 : ez = 0
  · exact ⟨.atom "ok", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c0]⟩
  by_cases c1 : ez = -65537
  · exact ⟨.atom "unknown", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c1]⟩
  by_cases c2 : ez = -65538
  · exact ⟨.atom "no_such_name", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c2]⟩
  by_cases c3 : ez = -65539
  · exact ⟨.atom "no_memory", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c3]⟩
  by_cases c4 : ez = -65540
  · exact ⟨.atom "bad_param", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c4]⟩
  by_cases c5 : ez = -65541
  · exact ⟨.atom "bad_reference", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c5]⟩
  by_cases c6 : ez = -65542
  · exact ⟨.atom "bad_state", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c6]⟩
  by_cases c7 : ez = -65543
  · exact ⟨.atom "bad_flags", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c7]⟩
  by_cases c8 : ez = -65544
  · exact ⟨.atom "unsupported", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c8]⟩
  by_cases c9 : ez = -65545
  · exact ⟨.atom "not_initialized", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c9]⟩
  by_cases c10 : ez = -65547
  · exact ⟨.atom "already_registered", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c10]⟩
  by_cases c11 : ez = -65548
  · exact ⟨.atom "collision", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c11]⟩
  by_cases c12 : ez = -65549
  · exact ⟨.atom "invalid", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c12]⟩
  by_cases c13 : ez = -65550
  · exact ⟨.atom "firewall", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c13]⟩
  by_cases c14 : ez = -65551
  · exact ⟨.atom "incompatible", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c14]⟩
  by_cases c15 : ez = -65552
  · exact ⟨.atom "bad_interface_index", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c15]⟩
  by_cases c16 : ez = -65553
  · exact ⟨.atom "refused", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c16]⟩
  by_cases c17 : ez = -65554
  · exact ⟨.atom "no_such_record", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c17]⟩
  by_cases c18 : ez = -65555
  · exact ⟨.atom "no_auth", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c18]⟩
  by_cases c19 : ez = -65563
  · exact ⟨.atom "service_not_running", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c19]⟩
  by_cases c20 : ez = -65568
  · exact ⟨.atom "timeout", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c20]⟩
  by_cases c21 : ez = -65569
  · exact ⟨.atom "defunct_connection", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c21]⟩
  by_cases c22 : ez = -65570
  · exact ⟨.atom "policy_denied", by simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1», c22]⟩
  refine ⟨.tuple #[.atom "code", .integer ez], ?_⟩
  simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1»]

private theorem map_put_map (k v : Lynx.Term) (es : List (Lynx.Term × Lynx.Term)) :
    Erlang.maps.«put/3» k v (.map es) = .ok (.map (Lynx.Term.mapPut k v es)) := rfl

private theorem upd_mux_nc (cl ord ops psa pu recs refs ph nc nr v : Lynx.Term) :
    Erlang.maps.«update/3» (.atom "next_context_id") v
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", ph), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)]) =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", ph), (.atom "next_context_id", v), (.atom "next_reg_index", nr)]) := rfl

private theorem upd_mux_nr (cl ord ops psa pu recs refs ph nc nr v : Lynx.Term) :
    Erlang.maps.«update/3» (.atom "next_reg_index") v
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", ph), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)]) =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", ph), (.atom "next_context_id", nc), (.atom "next_reg_index", v)]) := rfl

private theorem upd_mux_ops (cl ord ops psa pu recs refs ph nc nr v : Lynx.Term) :
    Erlang.maps.«update/3» (.atom "operations") v
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", ph), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)]) =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", v),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", ph), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)]) := rfl

private theorem upd_mux_ord (cl ord ops psa pu recs refs ph nc nr v : Lynx.Term) :
    Erlang.maps.«update/3» (.atom "op_order") v
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", ph), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)]) =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", v), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", ph), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)]) := rfl

private theorem upd_mux_recs (cl ord ops psa pu recs refs ph nc nr v : Lynx.Term) :
    Erlang.maps.«update/3» (.atom "records") v
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", ph), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)]) =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", v), (.atom "refs", refs),
        (.atom "phase", ph), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)]) := rfl

private theorem upd_mux_refs (cl ord ops psa pu recs refs ph nc nr v : Lynx.Term) :
    Erlang.maps.«update/3» (.atom "refs") v
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", ph), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)]) =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", v),
        (.atom "phase", ph), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)]) := rfl

private theorem upd_mux_claims (cl ord ops psa pu recs refs ph nc nr v : Lynx.Term) :
    Erlang.maps.«update/3» (.atom "claims") v
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", ph), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)]) =
    .ok (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", v), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", ph), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)]) := rfl

private theorem tryWith_andAlso_false {α : Type} {f : Lynx.Term → Except Lynx.Exception α}
    {g : Lynx.Exception → Except Lynx.Exception α} :
    Lynx.Except.tryWith
      (Lynx.Except.andAlso (Erlang.erlang.«/=/2» (.atom "false") (.atom "nil"))
        (Erlang.erlang.«/=/2» (.atom "false") (.atom "false"))) f g = f (.atom "false") := rfl

private theorem getMapKeys_mux_ids (cl ord ops psa pu recs refs ph nc nr : Lynx.Term) :
    Lynx.Term.getMapKeys [.atom "__struct__", .atom "next_context_id", .atom "next_reg_index"]
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", ph), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)]) =
    [.atom "Elixir.Zeroconf.Bonjour.Machine.Mux", nc, nr] := rfl

private theorem getMapKeys_hdr_ctx (ver dl fl op ctx ridx : Lynx.Term) :
    Lynx.Term.getMapKeys [.atom "__struct__", .atom "client_context"]
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
        (.atom "version", ver), (.atom "datalen", dl), (.atom "ipc_flags", fl),
        (.atom "op", op), (.atom "client_context", ctx), (.atom "reg_index", ridx)]) =
    [.atom "Elixir.Zeroconf.Bonjour.Wire.Header", ctx] := rfl

private theorem getMapKeys_hdr_ctx_reg (ver dl fl op ctx ridx : Lynx.Term) :
    Lynx.Term.getMapKeys [.atom "__struct__", .atom "client_context", .atom "reg_index"]
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
        (.atom "version", ver), (.atom "datalen", dl), (.atom "ipc_flags", fl),
        (.atom "op", op), (.atom "client_context", ctx), (.atom "reg_index", ridx)]) =
    [.atom "Elixir.Zeroconf.Bonjour.Wire.Header", ctx, ridx] := rfl

private theorem step_open_eq (cl ord ops psa pu recs refs nc nr ref req : Lynx.Term) :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", .atom "connected"), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)])
      (.tuple #[.atom "open", ref, req]) =
    Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_open/3»
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", .atom "connected"), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)])
      ref req := rfl

private theorem step_reg_rec_eq (cl ord ops psa pu recs refs nc nr ref rec : Lynx.Term) :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", .atom "connected"), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)])
      (.tuple #[.atom "register_record", ref, rec]) =
    Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_register_record/3»
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord), (.atom "operations", ops),
        (.atom "pending_sync_ack", psa), (.atom "pending_updates", pu),
        (.atom "records", recs), (.atom "refs", refs),
        (.atom "phase", .atom "connected"), (.atom "next_context_id", nc), (.atom "next_reg_index", nr)])
      ref rec := rfl

private theorem step_open_browse (idn idxn : Nat) (ref : String)
    (cl ord : Lynx.Term) (ops_es recs_es refs_es : List (Lynx.Term × Lynx.Term))
    (hid : idn < 2 ^ 64)
    (hfres : Erlang.erlang.«is_map_key/2» (.atom ref) (.map refs_es) = .ok (.atom "false")) :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord),
        (.atom "operations", .map ops_es), (.atom "pending_sync_ack", .atom "nil"),
        (.atom "pending_updates", .map []),
        (.atom "records", .map recs_es), (.atom "refs", .map refs_es),
        (.atom "phase", .atom "connected"),
        (.atom "next_context_id", .integer idn), (.atom "next_reg_index", .integer idxn)])
      (.tuple #[.atom "open", .atom ref,
        .tuple #[.atom "browse", .map [
          (.atom "domain", .bitstring ⟨#[108, 111, 99, 97, 108]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "flags", .integer 0),
          (.atom "interface_index", .integer 0),
          (.atom "regtype", .bitstring ⟨#[95, 104, 116, 116, 112, 46, 95, 116, 99, 112]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))]]]) =
      .ok (.tuple #[
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
          (.atom "claims", cl), (.atom "op_order", .cons (bin (u64BeBytes idn)) ord),
          (.atom "operations", .map (Lynx.Term.mapPut (bin (u64BeBytes idn))
            (.map [(.atom "ref", .atom ref), (.atom "kind", .atom "browse"),
              (.atom "context", bin (u64BeBytes idn)), (.atom "reg_index", .atom "nil"),
              (.atom "children", .nil), (.atom "registered?", .atom "false"),
              (.atom "last_mutation", .atom "nil"), (.atom "update_context", .atom "nil")]) ops_es)),
          (.atom "pending_sync_ack", .atom "nil"),
          (.atom "pending_updates", .map []),
          (.atom "records", .map recs_es),
          (.atom "refs", .map (Lynx.Term.mapPut (.atom ref) (.tuple #[.atom "op", bin (u64BeBytes idn)]) refs_es)),
          (.atom "phase", .atom "connected"),
          (.atom "next_context_id", .integer (idn + 1 : Nat)), (.atom "next_reg_index", .integer idxn)],
        Lynx.Term.list [.tuple #[.atom "send",
          bin ((u32BeBytes 1 ++ u32BeBytes browseBody.length ++ u32BeBytes 4 ++ u32BeBytes 6 ++ u64BeBytes idn ++ u32BeBytes 0) ++ browseBody)]]]) := by
  have h1 : ¬ (18446744073709551615 : Int) < (idn : Int) := by omega
  have hw := (wrap_and_take_header 6 4 0 (u64BeBytes idn) browseBody (by decide) (by decide) (by decide) (by simp [u64BeBytes]) (by decide)).1
  have hw_enc : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 6) (.integer 4) (bin (u64BeBytes idn)) (.integer 0) (bin browseBody) = _ := hw
  rw [step_open_eq, Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_open/3»]
  simp [Lynx.Term.getMapKeys, hfres, tryWith_andAlso_false, h1, prep_browse_shared,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
    validate_ipc_flags_4_nil,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    integerSegment_u64_big, enc_browse_payload, hw_enc,
    map_put_map, upd_mux_nc, upd_mux_ops, upd_mux_ord, upd_mux_refs]

private theorem step_register_shared (idn idxn : Nat) (ref : String)
    (cl ord : Lynx.Term) (ops_es recs_es refs_es : List (Lynx.Term × Lynx.Term))
    (hid : idn < 2 ^ 64) (hidx : idxn < 4294967295)
    (hfres : Erlang.erlang.«is_map_key/2» (.atom ref) (.map refs_es) = .ok (.atom "false"))
    (hnc : Elixir.Zeroconf.Bonjour.Machine.Mux.«has_unique_conflict?/6»
      cl sharedLocalLabels (.integer 1) (.integer 1) (.integer 0) (.atom "false") = .ok (.atom "false")) :
    Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", cl), (.atom "op_order", ord),
        (.atom "operations", .map ops_es), (.atom "pending_sync_ack", .atom "nil"),
        (.atom "pending_updates", .map []),
        (.atom "records", .map recs_es), (.atom "refs", .map refs_es),
        (.atom "phase", .atom "connected"),
        (.atom "next_context_id", .integer idn), (.atom "next_reg_index", .integer idxn)])
      (.tuple #[.atom "register_record", .atom ref,
        .map [(.atom "flags", .integer 16), (.atom "interface_index", .integer 0),
          (.atom "fullname", .bitstring ⟨#[115, 104, 97, 114, 101, 100, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "rr_type", .integer 1),
          (.atom "rr_class", .integer 1),
          (.atom "rdata", .bitstring ⟨#[10, 0, 0, 1]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "ttl", .integer 120)]]) =
      .ok (.tuple #[
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
          (.atom "claims", .cons (.tuple #[.integer idxn, sharedLocalLabels, .integer 1, .integer 1, .integer 0, .atom "false"]) cl),
          (.atom "op_order", .cons (bin (u64BeBytes idn)) ord),
          (.atom "operations", .map (Lynx.Term.mapPut (bin (u64BeBytes idn))
            (.map [(.atom "ref", .atom ref), (.atom "kind", .atom "reg_record"),
              (.atom "context", bin (u64BeBytes idn)), (.atom "reg_index", .integer idxn),
              (.atom "children", .nil), (.atom "registered?", .atom "false"),
              (.atom "last_mutation", .atom "nil"), (.atom "update_context", .atom "nil")]) ops_es)),
          (.atom "pending_sync_ack", .atom "nil"),
          (.atom "pending_updates", .map []),
          (.atom "records", .map (Lynx.Term.mapPut (.integer idxn)
            (.map [(.atom "ref", .atom ref), (.atom "context", bin (u64BeBytes idn)),
              (.atom "owner_context", .bitstring ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
              (.atom "kind", .atom "reg_record")]) recs_es)),
          (.atom "refs", .map (Lynx.Term.mapPut (.atom ref) (.tuple #[.atom "op", bin (u64BeBytes idn)]) refs_es)),
          (.atom "phase", .atom "connected"),
          (.atom "next_context_id", .integer (idn + 1 : Nat)), (.atom "next_reg_index", .integer (idxn + 1 : Nat))],
        Lynx.Term.list [.tuple #[.atom "send",
          bin ((u32BeBytes 1 ++ u32BeBytes sharedRecBody.length ++ u32BeBytes 4 ++ u32BeBytes 2 ++ u64BeBytes idn ++ u32BeBytes idxn) ++ sharedRecBody)]]]) := by
  have h1 : ¬ (18446744073709551615 : Int) < (idn : Int) := by omega
  have hi1 : ¬ (4294967295 : Int) ≤ (idxn : Int) := by omega
  have hidx_lt : idxn < 2 ^ 32 := by omega
  have hw := (wrap_and_take_header 2 4 idxn (u64BeBytes idn) sharedRecBody (by decide) (by decide) hidx_lt (by simp [u64BeBytes]) (by decide)).1
  have hw_enc : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 2) (.integer 4) (bin (u64BeBytes idn)) (.integer idxn) (bin sharedRecBody) = _ := hw
  rw [step_reg_rec_eq, Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_register_record/3»]
  simp [Lynx.Term.getMapKeys, hfres, tryWith_andAlso_false, h1, hi1,
    valid_scope_16, unique_flag_16, hnc,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
    validate_ipc_flags_4_nil,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    integerSegment_u64_big, enc_shared_rec_payload, norm_sharedLocal, hw_enc,
    map_put_map, upd_mux_nc, upd_mux_nr, upd_mux_ops, upd_mux_ord, upd_mux_recs, upd_mux_refs, upd_mux_claims]

theorem concurrent_ops_never_collide_on_context_or_reg_index (id idx : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.MuxLawsTest.«concurrent_ops_never_collide_on_context_or_reg_index:requires/2»
        id idx = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.MuxLawsTest.«concurrent_ops_never_collide_on_context_or_reg_index:ensures/2»
        id idx = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.MuxLawsTest.«concurrent_ops_never_collide_on_context_or_reg_index:requires/2»] at requires
  rcases requires with ⟨⟨⟨⟨⟨hid, hid1⟩, hidmax⟩, hidx⟩, hidx0⟩, hidxmax⟩
  cases id <;> simp [Erlang.erlang.«is_integer/1»] at hid
  cases idx <;> simp [Erlang.erlang.«is_integer/1»] at hidx
  rename_i idv idxv
  simp at hid1 hidmax hidx0 hidxmax
  obtain ⟨idn, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : Int) ≤ idv by omega)
  obtain ⟨idxn, rfl⟩ := Int.eq_ofNat_of_zero_le hidx0
  have hid_lt0 : idn < 2 ^ 64 := by omega
  have hid_lt1 : idn + 1 < 2 ^ 64 := by omega
  have hid_lt2 : idn + 2 < 2 ^ 64 := by omega
  have hid_lt3 : idn + 3 < 2 ^ 64 := by omega
  have hidx_lt0 : idxn < 2 ^ 32 := by omega
  have hidx_lt1 : idxn + 1 < 2 ^ 32 := by omega
  let c1 := u64BeBytes idn
  let c2 := u64BeBytes (idn + 1)
  let c3 := u64BeBytes (idn + 2)
  let c4 := u64BeBytes (idn + 3)
  have hw1_t := by simpa only [List.append_assoc] using
    (wrap_and_take_header 6 4 0 c1 browseBody (by decide) (by decide) (by decide) (by simp [c1, u64BeBytes]) (by decide)).2
  have hw2_t := by simpa only [List.append_assoc] using
    (wrap_and_take_header 6 4 0 c2 browseBody (by decide) (by decide) (by decide) (by simp [c2, u64BeBytes]) (by decide)).2
  have hw3_t := by simpa only [List.append_assoc] using
    (wrap_and_take_header 2 4 idxn c3 sharedRecBody (by decide) (by decide) hidx_lt0 (by simp [c3, u64BeBytes]) (by decide)).2
  have hw4_t := by simpa only [List.append_assoc] using
    (wrap_and_take_header 2 4 (idxn + 1) c4 sharedRecBody (by decide) (by decide) hidx_lt1 (by simp [c4, u64BeBytes]) (by decide)).2
  have hne01 : Erlang.erlang.«=/=/2» (bin c1) (bin c2) = .ok Lynx.Term.true :=
    bin_ne_of_u64_ne idn (idn + 1) hid_lt0 hid_lt1 (by omega)
  have hne02 : Erlang.erlang.«=/=/2» (bin c1) (bin c3) = .ok Lynx.Term.true :=
    bin_ne_of_u64_ne idn (idn + 2) hid_lt0 hid_lt2 (by omega)
  have hne03 : Erlang.erlang.«=/=/2» (bin c1) (bin c4) = .ok Lynx.Term.true :=
    bin_ne_of_u64_ne idn (idn + 3) hid_lt0 hid_lt3 (by omega)
  have hne12 : Erlang.erlang.«=/=/2» (bin c2) (bin c3) = .ok Lynx.Term.true :=
    bin_ne_of_u64_ne (idn + 1) (idn + 2) hid_lt1 hid_lt2 (by omega)
  have hne13 : Erlang.erlang.«=/=/2» (bin c2) (bin c4) = .ok Lynx.Term.true :=
    bin_ne_of_u64_ne (idn + 1) (idn + 3) hid_lt1 hid_lt3 (by omega)
  have hne23 : Erlang.erlang.«=/=/2» (bin c3) (bin c4) = .ok Lynx.Term.true :=
    bin_ne_of_u64_ne (idn + 2) (idn + 3) hid_lt2 hid_lt3 (by omega)
  have hidx_ne1 : (idxn : Int) ≠ 4294967295 := by omega
  have hidx_ne2 : (idxn : Int) + 1 ≠ 4294967295 := by omega
  have hidx_ne_pair : (idxn : Int) ≠ (idxn : Int) + 1 := by omega
  have hnc0 : Elixir.Zeroconf.Bonjour.Machine.Mux.«has_unique_conflict?/6»
      .nil sharedLocalLabels (.integer 1) (.integer 1) (.integer 0) (.atom "false") = .ok (.atom "false") := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«has_unique_conflict?/6»]; rfl
  have hnc1 : Elixir.Zeroconf.Bonjour.Machine.Mux.«has_unique_conflict?/6»
      (.cons (.tuple #[.integer idxn, sharedLocalLabels, .integer 1, .integer 1, .integer 0, .atom "false"]) .nil)
      sharedLocalLabels (.integer 1) (.integer 1) (.integer 0) (.atom "false") = .ok (.atom "false") := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«has_unique_conflict?/6»]
    simp [hnc0, Elixir.Zeroconf.Bonjour.Machine.Mux.«interfaces_overlap?/2»]
  have hs1 := step_open_browse idn idxn "b1" .nil .nil [] [] [] hid_lt0 rfl
  let ops1_es := Lynx.Term.mapPut (bin c1)
    (.map [(.atom "ref", .atom "b1"), (.atom "kind", .atom "browse"),
      (.atom "context", bin c1), (.atom "reg_index", .atom "nil"),
      (.atom "children", .nil), (.atom "registered?", .atom "false"),
      (.atom "last_mutation", .atom "nil"), (.atom "update_context", .atom "nil")]) []
  let refs1_es := Lynx.Term.mapPut (.atom "b1") (.tuple #[.atom "op", bin c1]) []
  have hs2 := step_open_browse (idn + 1) idxn "b2" .nil (.cons (bin c1) .nil) ops1_es [] refs1_es hid_lt1 rfl
  let ops2_es := Lynx.Term.mapPut (bin c2)
    (.map [(.atom "ref", .atom "b2"), (.atom "kind", .atom "browse"),
      (.atom "context", bin c2), (.atom "reg_index", .atom "nil"),
      (.atom "children", .nil), (.atom "registered?", .atom "false"),
      (.atom "last_mutation", .atom "nil"), (.atom "update_context", .atom "nil")]) ops1_es
  let refs2_es := Lynx.Term.mapPut (.atom "b2") (.tuple #[.atom "op", bin c2]) refs1_es
  have hs3 := step_register_shared (idn + 2) idxn "r1" .nil (.cons (bin c2) (.cons (bin c1) .nil)) ops2_es [] refs2_es hid_lt2 (by omega) rfl hnc0
  let cl3 := Lynx.Term.cons (.tuple #[.integer idxn, sharedLocalLabels, .integer 1, .integer 1, .integer 0, .atom "false"]) .nil
  let ops3_es := Lynx.Term.mapPut (bin c3)
    (.map [(.atom "ref", .atom "r1"), (.atom "kind", .atom "reg_record"),
      (.atom "context", bin c3), (.atom "reg_index", .integer idxn),
      (.atom "children", .nil), (.atom "registered?", .atom "false"),
      (.atom "last_mutation", .atom "nil"), (.atom "update_context", .atom "nil")]) ops2_es
  let recs3_es := Lynx.Term.mapPut (.integer idxn)
    (.map [(.atom "ref", .atom "r1"), (.atom "context", bin c3),
      (.atom "owner_context", .bitstring ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
      (.atom "kind", .atom "reg_record")]) []
  let refs3_es := Lynx.Term.mapPut (.atom "r1") (.tuple #[.atom "op", bin c3]) refs2_es
  have hs4 := step_register_shared (idn + 3) (idxn + 1) "r2" cl3
    (.cons (bin c3) (.cons (bin c2) (.cons (bin c1) .nil))) ops3_es recs3_es refs3_es hid_lt3 (by omega) rfl hnc1
  simp only [Elixir.Zeroconf.Bonjour.MuxLawsTest.«concurrent_ops_never_collide_on_context_or_reg_index:ensures/2»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«flag_shared/0»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«txt_record_index/0»,
    pure, Except.pure, bind, Except.bind]
  dsimp only [c1, c2, c3, c4] at hw1_t hw2_t hw3_t hw4_t hne01 hne02 hne03 hne12 hne13 hne23
  rw [hs1]; simp only [Lynx.Term.list]
  rw [hs2]; simp only [Lynx.Term.list]
  rw [hs3]; simp only [Lynx.Term.list]
  rw [hs4]; simp only [Lynx.Term.list, getMapKeys_mux_ids, List.append_assoc,
    hw1_t, hw2_t, hw3_t, hw4_t, getMapKeys_hdr_ctx, getMapKeys_hdr_ctx_reg]
  simp [hidx_ne1, hidx_ne2, hidx_ne_pair]
  simp only [hne01, hne02, hne03, hne12, hne13, hne23, and_self]
  exact ⟨⟨rfl, by omega⟩, by omega⟩

theorem unique_record_collision_and_release (ifi : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.MuxLawsTest.«unique_record_collision_and_release:requires/1»
        ifi = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.MuxLawsTest.«unique_record_collision_and_release:ensures/1»
        ifi = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.MuxLawsTest.«unique_record_collision_and_release:requires/1»] at requires
  rcases requires with ⟨⟨hi, hi0⟩, himax⟩
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  rename_i ifv
  simp at hi0 himax
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  have hi_lt : in_ < 2 ^ 32 := by omega
  let recBody : List UInt8 :=
    [0, 0, 0, 32] ++ u32BeBytes in_ ++
      [97, 108, 105, 97, 115, 46, 108, 111, 99, 97, 108, 46, 0, 0, 1, 0, 1, 0, 4, 192, 168, 1, 50, 0, 0, 0, 120]
  have hrec_len : recBody.length = 35 := by simp [recBody, u32BeBytes]
  have h32 : Lynx.Term.Bitstring.integerSegment (.integer 32) (.integer 32) 1 Bool.false = .ok (bin [0, 0, 0, 32]) := rfl
  have hz : Lynx.Term.Bitstring.integerSegment (.integer 0) (.integer 8) 1 Bool.false = .ok (bin [0]) := rfl
  have h1 : Lynx.Term.Bitstring.integerSegment (.integer 1) (.integer 16) 1 Bool.false = .ok (bin [0, 1]) := rfl
  have h120 : Lynx.Term.Bitstring.integerSegment (.integer 120) (.integer 32) 1 Bool.false = .ok (bin [0, 0, 0, 120]) := rfl
  have henc_rec :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
        (.tuple #[.atom "reg_record", .map [(.atom "flags", .integer 32),
          (.atom "interface_index", .integer in_),
          (.atom "fullname", .bitstring ⟨#[97, 108, 105, 97, 115, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "rr_type", .integer 1),
          (.atom "rr_class", .integer 1),
          (.atom "rdata", .bitstring ⟨#[192, 168, 1, 50]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "ttl", .integer 120)]]) =
      .ok (.tuple #[.atom "ok", .integer 2, bin recBody]) := by
    have hnf_a : Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1»
        (.bitstring ⟨#[97, 108, 105, 97, 115, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = .ok Lynx.Term.true := nf_aliasLocalDot
    have hba1 : Lynx.Term.Bitstring.binarySegment
        (.bitstring ⟨#[97, 108, 105, 97, 115, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
        (.atom "all") 8 = .ok (bin aliasLocalDotBytes) := binarySegment_all_bin aliasLocalDotBytes
    have hba2 : Lynx.Term.Bitstring.binarySegment
        (.bitstring ⟨#[192, 168, 1, 50]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
        (.atom "all") 8 = .ok (bin [192, 168, 1, 50]) := binarySegment_all_bin [192, 168, 1, 50]
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
      Lynx.Term.getMapKeys,
      himax, hnf_a, integerSegment_u32_big, h32, hz, h1, h120,
      hba1, hba2, append_bin, Except.bind]
    rfl
  have hw1 :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5»
        (.integer 2) (.integer 4) (bin [0, 0, 0, 0, 0, 0, 0, 1]) (.integer 0) (bin recBody) =
      .ok (.tuple #[.atom "ok",
        bin ((u32BeBytes 1 ++ u32BeBytes recBody.length ++ u32BeBytes 4 ++ u32BeBytes 2 ++
          [0, 0, 0, 0, 0, 0, 0, 1] ++ u32BeBytes 0) ++ recBody)]) :=
    (wrap_and_take_header 2 4 0 [0, 0, 0, 0, 0, 0, 0, 1] recBody (by decide) (by decide) (by decide) (by decide) (by omega)).1
  have hw3 :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5»
        (.integer 2) (.integer 4) (bin [0, 0, 0, 0, 0, 0, 0, 2]) (.integer 1) (bin recBody) =
      .ok (.tuple #[.atom "ok",
        bin ((u32BeBytes 1 ++ u32BeBytes recBody.length ++ u32BeBytes 4 ++ u32BeBytes 2 ++
          [0, 0, 0, 0, 0, 0, 0, 2] ++ u32BeBytes 1) ++ recBody)]) :=
    (wrap_and_take_header 2 4 1 [0, 0, 0, 0, 0, 0, 0, 2] recBody (by decide) (by decide) (by decide) (by decide) (by omega)).1
  have hrem_p :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
        (.tuple #[.atom "remove_record", .map [(.atom "flags", .integer 0)]]) =
      .ok (.tuple #[.atom "ok", .integer 3, bin [0, 0, 0, 0]]) := rfl
  have hrem_w :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5»
        (.integer 3) (.integer 4)
        (.bitstring ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))
        (.integer 0) (bin [0, 0, 0, 0]) =
      .ok (.tuple #[.atom "ok",
        bin [0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]) := rfl
  have hconflict :
      Elixir.Zeroconf.Bonjour.Machine.Mux.«has_unique_conflict?/6»
        (Lynx.Term.list [.tuple #[.integer 0, aliasLocalLabels, .integer 1, .integer 1, .integer in_, .atom "true"]])
        aliasLocalLabels (.integer 1) (.integer 1) (.integer in_) (.atom "true") =
      .ok Lynx.Term.true := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«has_unique_conflict?/6»]
    simp [Elixir.Zeroconf.Bonjour.Machine.Mux.«interfaces_overlap?/2»]
  have hno_conflict :
      Elixir.Zeroconf.Bonjour.Machine.Mux.«has_unique_conflict?/6»
        .nil aliasLocalLabels (.integer 1) (.integer 1) (.integer in_) (.atom "true") =
      .ok (.atom "false") := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«has_unique_conflict?/6»]; rfl
  have hrm_claim :
      Elixir.Zeroconf.Bonjour.Machine.Mux.«remove_claim/2»
        (Lynx.Term.list [.tuple #[.integer 0, aliasLocalLabels, .integer 1, .integer 1, .integer in_, .atom "true"]])
        (.integer 0) = .ok .nil := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«remove_claim/2»]
    simp only [Erlang.erlang.«=:=/2»]
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«remove_claim/2»]; rfl
  have hdel_order :
      Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_first/2»
        (Lynx.Term.list [bin [0, 0, 0, 0, 0, 0, 0, 1]]) (bin [0, 0, 0, 0, 0, 0, 0, 1]) = .ok .nil := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_first/2»]; rfl
  simp only [Elixir.Zeroconf.Bonjour.MuxLawsTest.«unique_record_collision_and_release:ensures/1»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«flag_unique/0»,
    pure, Except.pure, bind, Except.bind]
  simp [Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
    Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_register_record/3»,
    Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_cancel/2»,
    Elixir.Zeroconf.Bonjour.Machine.Mux.«remove_operation/2»,
    Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_optional_key/2»,
    valid_scope_32, unique_flag_32,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
    validate_ipc_flags_4_nil,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    Erlang.erlang.«is_map_key/2», tryWith_andAlso_false, zero_eq_nil_false,
    Erlang.maps.«put/3», Erlang.maps.«update/3»,
    Erlang.maps.«find/2», Erlang.maps.«remove/2»,
    Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup,
    integerSegment_u64_1, integerSegment_u64_2, norm_aliasLocal, norm_escapedAliasLocal,
    henc_rec, hw1, hw3, hrem_p, hrem_w,
    hconflict, hno_conflict, hrm_claim, hdel_order, drop_children_nil]

theorem async_error_correlates_by_context_and_keeps_siblings_alive (err_code : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.MuxLawsTest.«async_error_correlates_by_context_and_keeps_siblings_alive:requires/1»
        err_code = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.MuxLawsTest.«async_error_correlates_by_context_and_keeps_siblings_alive:ensures/1»
        err_code = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.MuxLawsTest.«async_error_correlates_by_context_and_keeps_siblings_alive:requires/1»] at requires
  rcases requires with ⟨he, _hne0⟩
  cases err_code <;> simp [Erlang.erlang.«is_integer/1»] at he
  rename_i ez
  obtain ⟨r, hr⟩ := error_reason_total ez
  have hno_conflict :
      Elixir.Zeroconf.Bonjour.Machine.Mux.«has_unique_conflict?/6»
        .nil dupLocalLabels (.integer 1) (.integer 1) (.integer 0) (.atom "true") =
      .ok (.atom "false") := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«has_unique_conflict?/6»]; rfl
  have hrm_claim :
      Elixir.Zeroconf.Bonjour.Machine.Mux.«remove_claim/2»
        (Lynx.Term.list [.tuple #[.integer 0, dupLocalLabels, .integer 1, .integer 1, .integer 0, .atom "true"]])
        (.integer 0) = .ok .nil := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«remove_claim/2»]
    simp only [Erlang.erlang.«=:=/2»]
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«remove_claim/2»]; rfl
  have hdel_order :
      Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_first/2»
        (Lynx.Term.list [bin [0, 0, 0, 0, 0, 0, 0, 2], bin [0, 0, 0, 0, 0, 0, 0, 1]])
        (bin [0, 0, 0, 0, 0, 0, 0, 1]) =
      .ok (Lynx.Term.list [bin [0, 0, 0, 0, 0, 0, 0, 2]]) := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_first/2»]
    simp [Erlang.erlang.«=:=/2», cmp_ctx1_ctx2]
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_first/2»]
    simp
  have hdel_order2 :
      Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_first/2»
        (Lynx.Term.list [bin [0, 0, 0, 0, 0, 0, 0, 2]])
        (bin [0, 0, 0, 0, 0, 0, 0, 2]) = .ok .nil := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_first/2»]; rfl
  have hw1 := wrap_and_take_header 2 4 0 [0, 0, 0, 0, 0, 0, 0, 1] dupRecBody (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw2 := wrap_and_take_header 6 4 0 [0, 0, 0, 0, 0, 0, 0, 2] browseBody (by decide) (by decide) (by decide) (by decide) (by decide)
  have hwc := wrap_and_take_header 63 0 0 [0, 0, 0, 0, 0, 0, 0, 2] [] (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw1_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 2) (.integer 4)
      (bin [0, 0, 0, 0, 0, 0, 0, 1]) (.integer 0) (bin dupRecBody) = _ := hw1.1
  have hw1_t := by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw1.2
  have hw2_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 6) (.integer 4)
      (bin [0, 0, 0, 0, 0, 0, 0, 2]) (.integer 0) (bin browseBody) = _ := hw2.1
  have hw2_t := by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw2.2
  have hwc_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 63) (.integer 0)
      (bin [0, 0, 0, 0, 0, 0, 0, 2]) (.integer 0) (bin []) = _ := hwc.1
  have hwc_t := by simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, List.length_nil] using hwc.2
  simp only [Elixir.Zeroconf.Bonjour.MuxLawsTest.«async_error_correlates_by_context_and_keeps_siblings_alive:ensures/1»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«flag_unique/0»,
    Elixir.Zeroconf.Bonjour.MuxLawsTest.lynx_literal_k4wpfg7k,
    Elixir.Zeroconf.Bonjour.MuxLawsTest.lynx_literal_r2vg4qgc,
    pure, Except.pure, bind, Except.bind]
  simp [Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
    Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_register_record/3»,
    Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_open/3»,
    prep_browse_shared,
    Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_reply/3»,
    Elixir.Zeroconf.Bonjour.Machine.Mux.«remove_operation/2»,
    Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_optional_key/2»,
    valid_scope_32, unique_flag_32,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
    validate_ipc_flags_4_nil, validate_ipc_flags_0_nil,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    Erlang.erlang.«is_map_key/2», tryWith_andAlso_false, zero_eq_nil_false,
    Erlang.maps.«put/3», Erlang.maps.«update/3»,
    Erlang.maps.«find/2», Erlang.maps.«remove/2»,
    Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup,
    integerSegment_u64_1, integerSegment_u64_2, norm_dupLocal, enc_dup_rec_payload, enc_browse_payload,
    enc_cancel_payload, hw1_e, hw1_t, hw2_e, hw2_t, hwc_e, hwc_t,
    hno_conflict, hrm_claim, hdel_order, hdel_order2, drop_children_nil,
    cmp_ctx2_ctx1, cmp_ctx1_ctx2, hr]
  rfl

private def muxStd (cl nc nr ord ops psa pu ph recs refs : Lynx.Term) : Lynx.Term :=
  .map [
    (.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
    (.atom "claims", cl),
    (.atom "next_context_id", nc),
    (.atom "next_reg_index", nr),
    (.atom "op_order", ord),
    (.atom "operations", ops),
    (.atom "pending_sync_ack", psa),
    (.atom "pending_updates", pu),
    (.atom "phase", ph),
    (.atom "records", recs),
    (.atom "refs", refs)
  ]

theorem service_mutation_error_and_child_cancel_safety (err_code : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.MuxLawsTest.«service_mutation_error_and_child_cancel_safety:requires/1»
        err_code = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.MuxLawsTest.«service_mutation_error_and_child_cancel_safety:ensures/1»
        err_code = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.MuxLawsTest.«service_mutation_error_and_child_cancel_safety:requires/1»] at requires
  rcases requires with ⟨he, _hne0⟩
  cases err_code <;> simp [Erlang.erlang.«is_integer/1»] at he
  rename_i ez
  obtain ⟨r, hr⟩ := error_reason_total ez
  let sc : Lynx.Term := bin [0, 0, 0, 0, 0, 0, 0, 1]
  let bc : Lynx.Term := bin [0, 0, 0, 0, 0, 0, 0, 2]
  have hws := wrap_and_take_header 5 4 0 [0, 0, 0, 0, 0, 0, 0, 1] regServiceBody (by decide) (by decide) (by decide) (by decide) (by decide)
  have hws_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 5) (.integer 4)
      sc (.integer 0) (bin regServiceBody) = _ := hws.1
  have hws_t := by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hws.2
  have hwa0_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 10) (.integer 4)
      sc (.integer 0) (bin addRecBody) = _ :=
    (wrap_and_take_header 10 4 0 [0, 0, 0, 0, 0, 0, 0, 1] addRecBody (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have hwa1_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 10) (.integer 4)
      sc (.integer 1) (bin addRecBody) = _ :=
    (wrap_and_take_header 10 4 1 [0, 0, 0, 0, 0, 0, 0, 1] addRecBody (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have hrem_p :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
        (.tuple #[.atom "remove_record", .map [(.atom "flags", .integer 0)]]) =
      .ok (.tuple #[.atom "ok", .integer 3, bin [0, 0, 0, 0]]) := rfl
  have hrem_w1_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 3) (.integer 4)
      sc (.integer 1) (bin [0, 0, 0, 0]) = _ :=
    (wrap_and_take_header 3 4 1 [0, 0, 0, 0, 0, 0, 0, 1] [0, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have hwb_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 6) (.integer 4)
      bc (.integer 0) (bin browseBody) = _ :=
    (wrap_and_take_header 6 4 0 [0, 0, 0, 0, 0, 0, 0, 2] browseBody (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have hwc1_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 63) (.integer 0)
      sc (.integer 0) (bin []) = _ :=
    (wrap_and_take_header 63 0 0 [0, 0, 0, 0, 0, 0, 0, 1] [] (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have hdel_order :
      Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_first/2»
        (Lynx.Term.list [bc, sc]) sc = .ok (Lynx.Term.list [bc]) := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_first/2»]
    simp [Erlang.erlang.«=:=/2», bc, sc, cmp_ctx1_ctx2]
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_first/2»]
    simp
  have hdc0 := delete_child_0 (.atom "c1")
  have hdc1 := delete_child_1 (.atom "c2")
  let op_svc_0 : Lynx.Term :=
    .map [(.atom "ref", .atom "svc1"), (.atom "kind", .atom "reg_service"),
      (.atom "context", sc), (.atom "reg_index", .atom "nil"),
      (.atom "children", .nil), (.atom "registered?", .atom "false"),
      (.atom "last_mutation", .atom "nil"), (.atom "update_context", .atom "nil")]
  let op_svc_reg : Lynx.Term :=
    .map [(.atom "ref", .atom "svc1"), (.atom "kind", .atom "reg_service"),
      (.atom "context", sc), (.atom "reg_index", .atom "nil"),
      (.atom "children", .nil), (.atom "registered?", .atom "true"),
      (.atom "last_mutation", .atom "nil"), (.atom "update_context", .atom "nil")]
  let op_svc_add0 : Lynx.Term :=
    .map [(.atom "ref", .atom "svc1"), (.atom "kind", .atom "reg_service"),
      (.atom "context", sc), (.atom "reg_index", .atom "nil"),
      (.atom "children", Lynx.Term.list [.tuple #[.integer 0, .atom "c1"]]),
      (.atom "registered?", .atom "true"),
      (.atom "last_mutation", .tuple #[.atom "add_record", .atom "c1", .integer 0]),
      (.atom "update_context", .atom "nil")]
  let op_svc_add1 : Lynx.Term :=
    .map [(.atom "ref", .atom "svc1"), (.atom "kind", .atom "reg_service"),
      (.atom "context", sc), (.atom "reg_index", .atom "nil"),
      (.atom "children", Lynx.Term.list [.tuple #[.integer 1, .atom "c2"]]),
      (.atom "registered?", .atom "true"),
      (.atom "last_mutation", .tuple #[.atom "add_record", .atom "c2", .integer 1]),
      (.atom "update_context", .atom "nil")]
  let op_svc_rm1 : Lynx.Term :=
    .map [(.atom "ref", .atom "svc1"), (.atom "kind", .atom "reg_service"),
      (.atom "context", sc), (.atom "reg_index", .atom "nil"),
      (.atom "children", .nil),
      (.atom "registered?", .atom "true"),
      (.atom "last_mutation", .tuple #[.atom "remove_record", .atom "c2"]),
      (.atom "update_context", .atom "nil")]
  let op_b : Lynx.Term :=
    .map [(.atom "ref", .atom "c2"), (.atom "kind", .atom "browse"),
      (.atom "context", bc), (.atom "reg_index", .atom "nil"),
      (.atom "children", .nil), (.atom "registered?", .atom "false"),
      (.atom "last_mutation", .atom "nil"), (.atom "update_context", .atom "nil")]
  let m0 := muxStd .nil (.integer 1) (.integer 0) .nil (.map []) (.atom "nil") (.map []) (.atom "connected") (.map []) (.map [])
  let m1 := muxStd .nil (.integer 2) (.integer 0) (Lynx.Term.list [sc]) (.map [(sc, op_svc_0)]) (.atom "nil") (.map []) (.atom "connected") (.map []) (.map [(.atom "svc1", .tuple #[.atom "op", sc])])
  let m2 := muxStd .nil (.integer 2) (.integer 0) (Lynx.Term.list [sc]) (.map [(sc, op_svc_reg)]) (.atom "nil") (.map []) (.atom "connected") (.map []) (.map [(.atom "svc1", .tuple #[.atom "op", sc])])
  let rec0 : Lynx.Term := .map [(.atom "ref", .atom "c1"), (.atom "context", sc), (.atom "owner_context", sc), (.atom "kind", .atom "add_record")]
  let m3 := muxStd .nil (.integer 2) (.integer 1) (Lynx.Term.list [sc]) (.map [(sc, op_svc_add0)]) (.atom "nil") (.map []) (.atom "connected") (.map [(.integer 0, rec0)]) (.map [(.atom "svc1", .tuple #[.atom "op", sc]), (.atom "c1", .tuple #[.atom "record", .integer 0])])
  let m4 := muxStd .nil (.integer 2) (.integer 1) (Lynx.Term.list [sc]) (.map [(sc, op_svc_reg)]) (.atom "nil") (.map []) (.atom "connected") (.map []) (.map [(.atom "svc1", .tuple #[.atom "op", sc])])
  let rec1 : Lynx.Term := .map [(.atom "ref", .atom "c2"), (.atom "context", sc), (.atom "owner_context", sc), (.atom "kind", .atom "add_record")]
  let m5 := muxStd .nil (.integer 2) (.integer 2) (Lynx.Term.list [sc]) (.map [(sc, op_svc_add1)]) (.atom "nil") (.map []) (.atom "connected") (.map [(.integer 1, rec1)]) (.map [(.atom "svc1", .tuple #[.atom "op", sc]), (.atom "c2", .tuple #[.atom "record", .integer 1])])
  let m6 := muxStd .nil (.integer 2) (.integer 2) (Lynx.Term.list [sc]) (.map [(sc, op_svc_rm1)]) (.atom "nil") (.map []) (.atom "connected") (.map []) (.map [(.atom "svc1", .tuple #[.atom "op", sc])])
  let m7 := muxStd .nil (.integer 3) (.integer 2) (Lynx.Term.list [bc, sc]) (.map [(sc, op_svc_rm1), (bc, op_b)]) (.atom "nil") (.map []) (.atom "connected") (.map []) (.map [(.atom "svc1", .tuple #[.atom "op", sc]), (.atom "c2", .tuple #[.atom "op", bc])])
  let m8 := muxStd .nil (.integer 3) (.integer 2) (Lynx.Term.list [bc]) (.map [(bc, op_b)]) (.atom "nil") (.map []) (.atom "connected") (.map []) (.map [(.atom "c2", .tuple #[.atom "op", bc])])
  have hs1 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m0 Elixir.Zeroconf.Bonjour.MuxLawsTest.lynx_literal_xrnnv7oc =
      .ok (.tuple #[m1, Lynx.Term.list [.tuple #[.atom "send",
        bin ((u32BeBytes 1 ++ u32BeBytes regServiceBody.length ++ u32BeBytes 4 ++ u32BeBytes 5 ++ [0, 0, 0, 0, 0, 0, 0, 1] ++ u32BeBytes 0) ++ regServiceBody)]]]) := by
    simp [m0, m1, muxStd, op_svc_0, sc,
      Elixir.Zeroconf.Bonjour.MuxLawsTest.lynx_literal_xrnnv7oc,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_open/3»,
      prep_reg_service_shared,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
      validate_ipc_flags_4_nil,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
      Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
      Erlang.erlang.«is_map_key/2», tryWith_andAlso_false,
      Erlang.maps.«put/3», Erlang.maps.«update/3»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup,
      integerSegment_u64_1, enc_reg_service_payload, hws_e]
  have hs2 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m1
      (.tuple #[.atom "reply",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "datalen", .integer 0), (.atom "ipc_flags", .integer 0),
          (.atom "reg_index", .integer 0), (.atom "version", .integer 1),
          (.atom "op", .integer 65), (.atom "client_context", sc)],
        Elixir.Zeroconf.Bonjour.MuxLawsTest.lynx_literal_jgx2zbo7]) =
      .ok (.tuple #[m2, Lynx.Term.list [.tuple #[.atom "deliver", .atom "svc1", Elixir.Zeroconf.Bonjour.MuxLawsTest.lynx_literal_jgx2zbo7]]]) := by
    simp [m1, m2, muxStd, op_svc_0, op_svc_reg, sc,
      Elixir.Zeroconf.Bonjour.MuxLawsTest.lynx_literal_jgx2zbo7,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_reply/3»,
      Erlang.maps.«put/3», Erlang.maps.«update/3», Erlang.maps.«find/2»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup]
  have hs3 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m2
      (.tuple #[.atom "add_record", .atom "svc1", .atom "c1",
        .map [(.atom "flags", .integer 0), (.atom "rdata", .bitstring ⟨#[1, 120]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "rr_type", .integer 16), (.atom "ttl", .integer 60)]]) =
      .ok (.tuple #[m3, Lynx.Term.list [.tuple #[.atom "send",
        bin ((u32BeBytes 1 ++ u32BeBytes addRecBody.length ++ u32BeBytes 4 ++ u32BeBytes 10 ++ [0, 0, 0, 0, 0, 0, 0, 1] ++ u32BeBytes 0) ++ addRecBody)]]]) := by
    simp [m2, m3, muxStd, op_svc_reg, op_svc_add0, rec0, sc,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_add_record/4»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«fetch_service_op/2»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
      validate_ipc_flags_4_nil,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
      Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
      Erlang.erlang.«is_map_key/2», tryWith_andAlso_false,
      Erlang.maps.«put/3», Erlang.maps.«update/3», Erlang.maps.«find/2»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup,
      enc_add_rec_payload, hwa0_e]
  have hs4 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m3
      (.tuple #[.atom "reply",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "datalen", .integer 0), (.atom "ipc_flags", .integer 0),
          (.atom "version", .integer 1), (.atom "op", .integer 73),
          (.atom "client_context", sc), (.atom "reg_index", .integer 0)],
        .tuple #[.atom "async_error", .map [(.atom "flags", .integer 0), (.atom "interface_index", .integer 0), (.atom "error", .integer ez)]]]) =
      .ok (.tuple #[m4, Lynx.Term.list [.tuple #[.atom "deliver", .atom "c1", .tuple #[.atom "error", r]]]]) := by
    simp [m3, m4, muxStd, op_svc_add0, op_svc_reg, rec0, sc,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_reply/3»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_service_mutation_error/4»,
      Erlang.maps.«put/3», Erlang.maps.«update/3», Erlang.maps.«find/2», Erlang.maps.«remove/2»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup,
      hdc0, hr]
  have hs5 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m4
      (.tuple #[.atom "add_record", .atom "svc1", .atom "c2",
        .map [(.atom "flags", .integer 0), (.atom "rdata", .bitstring ⟨#[1, 120]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "rr_type", .integer 16), (.atom "ttl", .integer 60)]]) =
      .ok (.tuple #[m5, Lynx.Term.list [.tuple #[.atom "send",
        bin ((u32BeBytes 1 ++ u32BeBytes addRecBody.length ++ u32BeBytes 4 ++ u32BeBytes 10 ++ [0, 0, 0, 0, 0, 0, 0, 1] ++ u32BeBytes 1) ++ addRecBody)]]]) := by
    simp [m4, m5, muxStd, op_svc_reg, op_svc_add1, rec1, sc,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_add_record/4»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«fetch_service_op/2»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
      validate_ipc_flags_4_nil,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
      Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
      Erlang.erlang.«is_map_key/2», tryWith_andAlso_false,
      Erlang.maps.«put/3», Erlang.maps.«update/3», Erlang.maps.«find/2»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup,
      enc_add_rec_payload, hwa1_e]
  have hs6 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m5 (.tuple #[.atom "cancel", .atom "c2"]) =
      .ok (.tuple #[m6, Lynx.Term.list [.tuple #[.atom "send",
        bin ((u32BeBytes 1 ++ u32BeBytes 4 ++ u32BeBytes 4 ++ u32BeBytes 3 ++ [0, 0, 0, 0, 0, 0, 0, 1] ++ u32BeBytes 1) ++ [0, 0, 0, 0])]]]) := by
    simp [m5, m6, muxStd, op_svc_add1, op_svc_rm1, rec1, sc,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_cancel/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«remove_child_from_service/4»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
      validate_ipc_flags_4_nil,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
      Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
      Erlang.maps.«put/3», Erlang.maps.«update/3», Erlang.maps.«find/2», Erlang.maps.«remove/2»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup,
      hrem_p, hrem_w1_e, hdc1]
  have hs7 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m6
      (.tuple #[.atom "open", .atom "c2",
        .tuple #[.atom "browse", .map [
          (.atom "domain", .bitstring ⟨#[108, 111, 99, 97, 108]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "flags", .integer 0), (.atom "interface_index", .integer 0),
          (.atom "regtype", .bitstring ⟨#[95, 104, 116, 116, 112, 46, 95, 116, 99, 112]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _))]]]) =
      .ok (.tuple #[m7, Lynx.Term.list [.tuple #[.atom "send",
        bin ((u32BeBytes 1 ++ u32BeBytes browseBody.length ++ u32BeBytes 4 ++ u32BeBytes 6 ++ [0, 0, 0, 0, 0, 0, 0, 2] ++ u32BeBytes 0) ++ browseBody)]]]) := by
    simp [m6, m7, muxStd, op_svc_rm1, op_b, sc, bc,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_open/3»,
      prep_browse_shared,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
      validate_ipc_flags_4_nil,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
      Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
      Erlang.erlang.«is_map_key/2», tryWith_andAlso_false,
      Erlang.maps.«put/3», Erlang.maps.«update/3»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup,
      integerSegment_u64_2, enc_browse_payload, hwb_e, cmp_ctx2_ctx1]
  have hs8 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m7 (.tuple #[.atom "cancel", .atom "svc1"]) =
      .ok (.tuple #[m8, Lynx.Term.list [.tuple #[.atom "send",
        bin ((u32BeBytes 1 ++ u32BeBytes 0 ++ u32BeBytes 0 ++ u32BeBytes 63 ++ [0, 0, 0, 0, 0, 0, 0, 1] ++ u32BeBytes 0) ++ [])]]]) := by
    simp [m7, m8, muxStd, op_svc_rm1, op_b, sc, bc,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_cancel/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«remove_operation/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_optional_key/2»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
      validate_ipc_flags_0_nil,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
      Erlang.maps.«update/3», Erlang.maps.«find/2», Erlang.maps.«remove/2»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup,
      enc_cancel_payload, hwc1_e, hdel_order, drop_children_nil, cmp_ctx1_ctx2]
  simp only [Elixir.Zeroconf.Bonjour.MuxLawsTest.«service_mutation_error_and_child_cancel_safety:ensures/1»,
    pure, Except.pure, bind, Except.bind]
  have hs1' : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", .nil), (.atom "next_context_id", .integer 1),
        (.atom "next_reg_index", .integer 0), (.atom "op_order", .nil),
        (.atom "operations", .map []), (.atom "pending_sync_ack", .atom "nil"),
        (.atom "pending_updates", .map []), (.atom "phase", .atom "connected"),
        (.atom "records", .map []), (.atom "refs", .map [])])
      Elixir.Zeroconf.Bonjour.MuxLawsTest.lynx_literal_xrnnv7oc =
      .ok (.tuple #[m1, Lynx.Term.list [.tuple #[.atom "send",
        bin ((u32BeBytes 1 ++ u32BeBytes regServiceBody.length ++ u32BeBytes 4 ++ u32BeBytes 5 ++ [0, 0, 0, 0, 0, 0, 0, 1] ++ u32BeBytes 0) ++ regServiceBody)]]]) := hs1
  have hguard_svc : Erlang.erlang.«=:=/2»
      Elixir.Zeroconf.Bonjour.MuxLawsTest.lynx_literal_jgx2zbo7
      Elixir.Zeroconf.Bonjour.MuxLawsTest.lynx_literal_jgx2zbo7 = .ok Lynx.Term.true := rfl
  rw [hs1']
  simp only [Lynx.Term.list, List.append_assoc, List.cons_append, List.nil_append, hws_t, getMapKeys_hdr_ctx]
  rw [hs2]
  simp only [Lynx.Term.list, hguard_svc, Lynx.Except.guard, Lynx.Term.true]
  rw [hs3]; simp only [Lynx.Term.list]
  rw [hs4]; simp only [Lynx.Term.list]
  rw [hs5]; simp only [Lynx.Term.list]
  rw [hs6]; simp only [Lynx.Term.list]
  rw [hs7]; simp only [Lynx.Term.list]
  rw [hs8]; simp only [Lynx.Term.list]
  simp [m4, m8, muxStd, sc, bc, hr, Lynx.Term.getMapKeys, Erlang.erlang.«is_map_key/2», Lynx.Term.mapLookup]
  rfl

theorem addrinfo_filters_non_a_aaaa_and_no_such_record (rr_type flags ifi rdata ttl : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.MuxLawsTest.«addrinfo_filters_non_a_aaaa_and_no_such_record:requires/5»
        rr_type flags ifi rdata ttl = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.MuxLawsTest.«addrinfo_filters_non_a_aaaa_and_no_such_record:ensures/5»
        rr_type flags ifi rdata ttl = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.MuxLawsTest.«addrinfo_filters_non_a_aaaa_and_no_such_record:requires/5»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨hrt, hne1⟩, hne28⟩, hf⟩, hi⟩, hrb⟩, httl⟩
  cases rr_type <;> simp [Erlang.erlang.«is_integer/1»] at hrt
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases rdata <;> simp [Erlang.erlang.«is_binary/1»] at hrb
  cases ttl <;> simp [Erlang.erlang.«is_integer/1»] at httl
  rename_i rtv fv ifv rdbytes rdtr rdv tv
  simp at hne1 hne28
  have hw1 := wrap_and_take_header 15 4 0 [0, 0, 0, 0, 0, 0, 0, 1] addrinfoBody (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw1_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 15) (.integer 4)
      (bin [0, 0, 0, 0, 0, 0, 0, 1]) (.integer 0) (bin addrinfoBody) = _ := hw1.1
  have hw1_t := by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw1.2
  have hdec_ip :
      Elixir.Zeroconf.Bonjour.Machine.Mux.«decode_ip_rdata/2» (.integer 1)
        (.bitstring ⟨#[10, 0, 1, 2]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
      .ok (.tuple #[.atom "ok", .tuple #[.integer 10, .integer 0, .integer 1, .integer 2]]) := rfl
  have hpd_reason :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«error_reason/1» (.integer (-65570)) =
        .ok (.atom "policy_denied") := rfl
  simp only [Elixir.Zeroconf.Bonjour.MuxLawsTest.«addrinfo_filters_non_a_aaaa_and_no_such_record:ensures/5»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«err_no_such_record/0»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«err_policy_denied/0»,
    Elixir.Zeroconf.Bonjour.MuxLawsTest.lynx_literal_nbl22hfi,
    Elixir.Zeroconf.Bonjour.MuxLawsTest.lynx_literal_hyv6nzkf,
    pure, Except.pure, bind, Except.bind]
  simp [Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
    Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_open/3»,
    prep_addrinfo_shared,
    Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_reply/3»,
    Elixir.Zeroconf.Bonjour.Machine.Mux.«filter_addrinfo_reply/3»,
    hdec_ip, hpd_reason,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«type_a/0»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«type_aaaa/0»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«err_no_such_record/0»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
    validate_ipc_flags_4_nil,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    Erlang.erlang.«is_map_key/2», tryWith_andAlso_false,
    Erlang.maps.«put/3», Erlang.maps.«update/3»,
    Erlang.maps.«find/2»,
    Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup,
    integerSegment_u64_1, enc_addrinfo_payload, hw1_e, hw1_t, hne1, hne28]
  rfl

theorem eof_fanout_releases_pending_sync_and_active_watchers (caller : Lynx.Term) :
    Elixir.Zeroconf.Bonjour.MuxLawsTest.«eof_fanout_releases_pending_sync_and_active_watchers:ensures/1»
      caller = .ok Lynx.Term.true := by
  have hw1_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 6) (.integer 4)
      (bin [0, 0, 0, 0, 0, 0, 0, 1]) (.integer 0) (bin browseBody) = _ :=
    (wrap_and_take_header 6 4 0 [0, 0, 0, 0, 0, 0, 0, 1] browseBody (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have hw2_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 6) (.integer 4)
      (bin [0, 0, 0, 0, 0, 0, 0, 2]) (.integer 0) (bin browseBody) = _ :=
    (wrap_and_take_header 6 4 0 [0, 0, 0, 0, 0, 0, 0, 2] browseBody (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have hcoll0 :
      Elixir.Zeroconf.Bonjour.Machine.Mux.«collect_eof_deliveries/3» .nil (.map []) .nil = .ok .nil := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«collect_eof_deliveries/3»]; rfl
  have hcoll2 :
      ∀ ops,
      Erlang.maps.«find/2» (bin [0, 0, 0, 0, 0, 0, 0, 1]) ops =
        .ok (.tuple #[.atom "ok", .map [(.atom "ref", .atom "w1"), (.atom "kind", .atom "browse"),
          (.atom "context", bin [0, 0, 0, 0, 0, 0, 0, 1]), (.atom "reg_index", .atom "nil"),
          (.atom "children", .nil), (.atom "registered?", .atom "false"),
          (.atom "last_mutation", .atom "nil"), (.atom "update_context", .atom "nil")]]) →
      Erlang.maps.«find/2» (bin [0, 0, 0, 0, 0, 0, 0, 2]) ops =
        .ok (.tuple #[.atom "ok", .map [(.atom "ref", .atom "w2"), (.atom "kind", .atom "browse"),
          (.atom "context", bin [0, 0, 0, 0, 0, 0, 0, 2]), (.atom "reg_index", .atom "nil"),
          (.atom "children", .nil), (.atom "registered?", .atom "false"),
          (.atom "last_mutation", .atom "nil"), (.atom "update_context", .atom "nil")]]) →
      Elixir.Zeroconf.Bonjour.Machine.Mux.«collect_eof_deliveries/3»
        (Lynx.Term.list [bin [0, 0, 0, 0, 0, 0, 0, 1], bin [0, 0, 0, 0, 0, 0, 0, 2]]) ops .nil =
      .ok (Lynx.Term.list [
        .tuple #[.atom "deliver", .atom "w1", .tuple #[.atom "error", .atom "closed"]],
        .tuple #[.atom "deliver", .atom "w2", .tuple #[.atom "error", .atom "closed"]]]) := by
    intro ops h1 h2
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«collect_eof_deliveries/3».eq_def]
    simp [h1, Lynx.Term.getMapKeys]
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«collect_eof_deliveries/3».eq_def]
    simp [h2, Lynx.Term.getMapKeys]
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«collect_eof_deliveries/3».eq_def]
    simp [Erlang.lists.«reverse/1»]
  simp only [Elixir.Zeroconf.Bonjour.MuxLawsTest.«eof_fanout_releases_pending_sync_and_active_watchers:ensures/1»,
    bind, Except.bind]
  simp [Elixir.Zeroconf.Bonjour.Machine.Mux.«new/0»,
    Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
    Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_open/3»,
    prep_browse_shared,
    Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_eof/1»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
    enc_conn_payload,
    validate_ipc_flags_4_nil, validate_ipc_flags_0_nil, wrap_conn_frame,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    Erlang.erlang.«is_map_key/2», tryWith_andAlso_false,
    list_append_nil_left, list_append_singleton_nil,
    Erlang.maps.«put/3», Erlang.maps.«update/3»,
    Erlang.maps.«find/2», Erlang.lists.«reverse/1»,
    Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup,
    integerSegment_u64_1, integerSegment_u64_2, enc_browse_payload, hw1_e, hw2_e,
    cmp_ctx2_ctx1, hcoll0, hcoll2]

private def upd1Body : List UInt8 :=
  [0, 0, 0, 0, 0, 4, 10, 0, 0, 2, 0, 0, 0, 60]

private def upd2Body : List UInt8 :=
  [0, 0, 0, 0, 0, 4, 10, 0, 0, 3, 0, 0, 0, 90]

private theorem enc_upd1_payload :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
      (.tuple #[.atom "update_record", .map [
        (.atom "flags", .integer 0),
        (.atom "rdata", .bitstring ⟨#[10, 0, 0, 2]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "ttl", .integer 60)]]) =
    .ok (.tuple #[.atom "ok", .integer 11, bin upd1Body]) := rfl

private theorem enc_upd2_payload :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
      (.tuple #[.atom "update_record", .map [
        (.atom "flags", .integer 0),
        (.atom "rdata", .bitstring ⟨#[10, 0, 0, 3]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
        (.atom "ttl", .integer 90)]]) =
    .ok (.tuple #[.atom "ok", .integer 11, bin upd2Body]) := rfl

private theorem integerSegment_u64_3 :
    Lynx.Term.Bitstring.integerSegment (.integer 3) (.integer 64) 1 Bool.false =
      .ok (bin [0, 0, 0, 0, 0, 0, 0, 3]) := rfl

private theorem integerSegment_u64_4 :
    Lynx.Term.Bitstring.integerSegment (.integer 4) (.integer 64) 1 Bool.false =
      .ok (bin [0, 0, 0, 0, 0, 0, 0, 4]) := rfl

private theorem cmp_ctx_ne (a b : List UInt8) (hne : a ≠ b) :
    Lynx.Term.compareExact ((bin a).fuel (bin b)) (bin a) (bin b) ≠ .eq := by
  intro h
  have heq := Lynx.Term.eq_of_canonical (.bitstring _ _ _) (.bitstring _ _ _) h
  have hba : ByteArray.mk a.toArray = ByteArray.mk b.toArray := by
    injection heq
  have hlist : a = b := by
    have := congrArg (fun x => x.data.toList) hba
    simpa using this
  exact hne hlist

private theorem cmp_ctx3_ctx1 :
    Lynx.Term.compareExact ((bin [0, 0, 0, 0, 0, 0, 0, 3]).fuel (bin [0, 0, 0, 0, 0, 0, 0, 1]))
      (bin [0, 0, 0, 0, 0, 0, 0, 3]) (bin [0, 0, 0, 0, 0, 0, 0, 1]) ≠ .eq :=
  cmp_ctx_ne _ _ (by decide)

private theorem cmp_ctx3_ctx2 :
    Lynx.Term.compareExact ((bin [0, 0, 0, 0, 0, 0, 0, 3]).fuel (bin [0, 0, 0, 0, 0, 0, 0, 2]))
      (bin [0, 0, 0, 0, 0, 0, 0, 3]) (bin [0, 0, 0, 0, 0, 0, 0, 2]) ≠ .eq :=
  cmp_ctx_ne _ _ (by decide)

private theorem cmp_ctx4_ctx1 :
    Lynx.Term.compareExact ((bin [0, 0, 0, 0, 0, 0, 0, 4]).fuel (bin [0, 0, 0, 0, 0, 0, 0, 1]))
      (bin [0, 0, 0, 0, 0, 0, 0, 4]) (bin [0, 0, 0, 0, 0, 0, 0, 1]) ≠ .eq :=
  cmp_ctx_ne _ _ (by decide)

private theorem cmp_ctx4_ctx2 :
    Lynx.Term.compareExact ((bin [0, 0, 0, 0, 0, 0, 0, 4]).fuel (bin [0, 0, 0, 0, 0, 0, 0, 2]))
      (bin [0, 0, 0, 0, 0, 0, 0, 4]) (bin [0, 0, 0, 0, 0, 0, 0, 2]) ≠ .eq :=
  cmp_ctx_ne _ _ (by decide)

private theorem cmp_ctx4_ctx3 :
    Lynx.Term.compareExact ((bin [0, 0, 0, 0, 0, 0, 0, 4]).fuel (bin [0, 0, 0, 0, 0, 0, 0, 3]))
      (bin [0, 0, 0, 0, 0, 0, 0, 4]) (bin [0, 0, 0, 0, 0, 0, 0, 3]) ≠ .eq :=
  cmp_ctx_ne _ _ (by decide)

private theorem cmp_ctx3_ctx4 :
    Lynx.Term.compareExact ((bin [0, 0, 0, 0, 0, 0, 0, 3]).fuel (bin [0, 0, 0, 0, 0, 0, 0, 4]))
      (bin [0, 0, 0, 0, 0, 0, 0, 3]) (bin [0, 0, 0, 0, 0, 0, 0, 4]) ≠ .eq :=
  cmp_ctx_ne _ _ (by decide)

theorem record_update_preserves_delayed_errors_and_isolates_cancel (err1 err2 : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.MuxLawsTest.«record_update_preserves_delayed_errors_and_isolates_cancel:requires/2»
        err1 err2 = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.MuxLawsTest.«record_update_preserves_delayed_errors_and_isolates_cancel:ensures/2»
        err1 err2 = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.MuxLawsTest.«record_update_preserves_delayed_errors_and_isolates_cancel:requires/2»] at requires
  rcases requires with ⟨⟨⟨he1, _hne1⟩, he2⟩, _hne2⟩
  cases err1 <;> simp [Erlang.erlang.«is_integer/1»] at he1
  cases err2 <;> simp [Erlang.erlang.«is_integer/1»] at he2
  rename_i ez1 ez2
  obtain ⟨r1, hr1⟩ := error_reason_total ez1
  obtain ⟨r2, hr2⟩ := error_reason_total ez2
  let rc1 : Lynx.Term := bin [0, 0, 0, 0, 0, 0, 0, 1]
  let rc2 : Lynx.Term := bin [0, 0, 0, 0, 0, 0, 0, 2]
  let u1 : Lynx.Term := bin [0, 0, 0, 0, 0, 0, 0, 3]
  let u2 : Lynx.Term := bin [0, 0, 0, 0, 0, 0, 0, 4]
  let zctx : Lynx.Term := .bitstring ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)
  have hw_r1 := wrap_and_take_header 2 4 0 [0, 0, 0, 0, 0, 0, 0, 1] dupRecBody (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw_r1_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 2) (.integer 4)
      rc1 (.integer 0) (bin dupRecBody) = _ := hw_r1.1
  have hw_r1_t := by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw_r1.2
  have hw_r2 := wrap_and_take_header 2 4 1 [0, 0, 0, 0, 0, 0, 0, 2] sharedRecBody (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw_r2_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 2) (.integer 4)
      rc2 (.integer 1) (bin sharedRecBody) = _ := hw_r2.1
  have hw_r2_t := by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw_r2.2
  have hw_u1a := wrap_and_take_header 11 4 0 [0, 0, 0, 0, 0, 0, 0, 3] upd1Body (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw_u1a_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 11) (.integer 4)
      u1 (.integer 0) (bin upd1Body) = _ := hw_u1a.1
  have hw_u1a_t := by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw_u1a.2
  have hw_u1b := wrap_and_take_header 11 4 0 [0, 0, 0, 0, 0, 0, 0, 3] upd2Body (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw_u1b_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 11) (.integer 4)
      u1 (.integer 0) (bin upd2Body) = _ := hw_u1b.1
  have hw_u1b_t := by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw_u1b.2
  have hw_u2 := wrap_and_take_header 11 4 1 [0, 0, 0, 0, 0, 0, 0, 4] upd1Body (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw_u2_e : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer 11) (.integer 4)
      u2 (.integer 1) (bin upd1Body) = _ := hw_u2.1
  have hw_u2_t := by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw_u2.2
  have hrem_p :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
        (.tuple #[.atom "remove_record", .map [(.atom "flags", .integer 0)]]) =
      .ok (.tuple #[.atom "ok", .integer 3, bin [0, 0, 0, 0]]) := rfl
  have hrem_w0 :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5»
        (.integer 3) (.integer 4) zctx (.integer 0) (bin [0, 0, 0, 0]) =
      .ok (.tuple #[.atom "ok",
        bin [0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]) := rfl
  let claim0 : Lynx.Term := .tuple #[.integer 0, dupLocalLabels, .integer 1, .integer 1, .integer 0, .atom "true"]
  let claim1 : Lynx.Term := .tuple #[.integer 1, sharedLocalLabels, .integer 1, .integer 1, .integer 0, .atom "false"]
  have hnc0 :
      Elixir.Zeroconf.Bonjour.Machine.Mux.«has_unique_conflict?/6»
        .nil dupLocalLabels (.integer 1) (.integer 1) (.integer 0) (.atom "true") =
      .ok (.atom "false") := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«has_unique_conflict?/6»]; rfl
  have hnc1 :
      Elixir.Zeroconf.Bonjour.Machine.Mux.«has_unique_conflict?/6»
        (Lynx.Term.list [claim0]) sharedLocalLabels (.integer 1) (.integer 1) (.integer 0) (.atom "false") =
      .ok (.atom "false") := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«has_unique_conflict?/6»]
    have hneq : Erlang.erlang.«==/2» dupLocalLabels sharedLocalLabels = .ok (.atom "false") := rfl
    simp [hneq]
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«has_unique_conflict?/6»]; rfl
  have hrm_claim0 :
      Elixir.Zeroconf.Bonjour.Machine.Mux.«remove_claim/2»
        (Lynx.Term.list [claim1, claim0]) (.integer 0) =
      .ok (Lynx.Term.list [claim1]) := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«remove_claim/2»]
    simp [claim1]
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«remove_claim/2»]
    simp [claim0]
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«remove_claim/2»]; rfl
  have hdel_order :
      Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_first/2»
        (Lynx.Term.list [rc2, rc1]) rc1 = .ok (Lynx.Term.list [rc2]) := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_first/2»]
    simp [Erlang.erlang.«=:=/2», rc1, rc2, cmp_ctx1_ctx2]
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_first/2»]
    simp
  let op_r1_0 : Lynx.Term :=
    .map [(.atom "ref", .atom "r1"), (.atom "kind", .atom "reg_record"),
      (.atom "context", rc1), (.atom "reg_index", .integer 0),
      (.atom "children", .nil), (.atom "registered?", .atom "false"),
      (.atom "last_mutation", .atom "nil"), (.atom "update_context", .atom "nil")]
  let op_r1_u : Lynx.Term :=
    .map [(.atom "ref", .atom "r1"), (.atom "kind", .atom "reg_record"),
      (.atom "context", rc1), (.atom "reg_index", .integer 0),
      (.atom "children", .nil), (.atom "registered?", .atom "false"),
      (.atom "last_mutation", .atom "nil"), (.atom "update_context", u1)]
  let op_r2_0 : Lynx.Term :=
    .map [(.atom "ref", .atom "r2"), (.atom "kind", .atom "reg_record"),
      (.atom "context", rc2), (.atom "reg_index", .integer 1),
      (.atom "children", .nil), (.atom "registered?", .atom "false"),
      (.atom "last_mutation", .atom "nil"), (.atom "update_context", .atom "nil")]
  let op_r2_u : Lynx.Term :=
    .map [(.atom "ref", .atom "r2"), (.atom "kind", .atom "reg_record"),
      (.atom "context", rc2), (.atom "reg_index", .integer 1),
      (.atom "children", .nil), (.atom "registered?", .atom "false"),
      (.atom "last_mutation", .atom "nil"), (.atom "update_context", u2)]
  let rec0 : Lynx.Term :=
    .map [(.atom "ref", .atom "r1"), (.atom "context", rc1), (.atom "owner_context", zctx), (.atom "kind", .atom "reg_record")]
  let rec1 : Lynx.Term :=
    .map [(.atom "ref", .atom "r2"), (.atom "context", rc2), (.atom "owner_context", zctx), (.atom "kind", .atom "reg_record")]
  let m0 := muxStd .nil (.integer 1) (.integer 0) .nil (.map []) (.atom "nil") (.map []) (.atom "connected") (.map []) (.map [])
  let m1 := muxStd (Lynx.Term.list [claim0]) (.integer 2) (.integer 1) (Lynx.Term.list [rc1]) (.map [(rc1, op_r1_0)]) (.atom "nil") (.map []) (.atom "connected") (.map [(.integer 0, rec0)]) (.map [(.atom "r1", .tuple #[.atom "op", rc1])])
  let m2 := muxStd (Lynx.Term.list [claim1, claim0]) (.integer 3) (.integer 2) (Lynx.Term.list [rc2, rc1]) (.map [(rc1, op_r1_0), (rc2, op_r2_0)]) (.atom "nil") (.map []) (.atom "connected") (.map [(.integer 0, rec0), (.integer 1, rec1)]) (.map [(.atom "r1", .tuple #[.atom "op", rc1]), (.atom "r2", .tuple #[.atom "op", rc2])])
  let m3 := muxStd (Lynx.Term.list [claim1, claim0]) (.integer 4) (.integer 2) (Lynx.Term.list [rc2, rc1]) (.map [(rc1, op_r1_u), (rc2, op_r2_0)]) (.atom "nil") (.map [(u1, .tuple #[rc1, .atom "r1"])]) (.atom "connected") (.map [(.integer 0, rec0), (.integer 1, rec1)]) (.map [(.atom "r1", .tuple #[.atom "op", rc1]), (.atom "r2", .tuple #[.atom "op", rc2])])
  let m5 := muxStd (Lynx.Term.list [claim1, claim0]) (.integer 5) (.integer 2) (Lynx.Term.list [rc2, rc1]) (.map [(rc1, op_r1_u), (rc2, op_r2_u)]) (.atom "nil") (.map [(u1, .tuple #[rc1, .atom "r1"]), (u2, .tuple #[rc2, .atom "r2"])]) (.atom "connected") (.map [(.integer 0, rec0), (.integer 1, rec1)]) (.map [(.atom "r1", .tuple #[.atom "op", rc1]), (.atom "r2", .tuple #[.atom "op", rc2])])
  let m9 := muxStd (Lynx.Term.list [claim1]) (.integer 5) (.integer 2) (Lynx.Term.list [rc2]) (.map [(rc2, op_r2_u)]) (.atom "nil") (.map [(u2, .tuple #[rc2, .atom "r2"])]) (.atom "connected") (.map [(.integer 1, rec1)]) (.map [(.atom "r2", .tuple #[.atom "op", rc2])])
  let m11 := muxStd .nil (.integer 5) (.integer 2) .nil (.map []) (.atom "nil") (.map []) (.atom "closed") (.map []) (.map [])
  have hcoll1 :
      Elixir.Zeroconf.Bonjour.Machine.Mux.«collect_eof_deliveries/3»
        (Lynx.Term.list [rc2]) (.map [(rc2, op_r2_u)]) .nil =
      .ok (Lynx.Term.list [.tuple #[.atom "deliver", .atom "r2", .tuple #[.atom "error", .atom "closed"]]]) := by
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«collect_eof_deliveries/3».eq_def]
    simp [op_r2_u, Erlang.maps.«find/2», Lynx.Term.mapLookup, Lynx.Term.getMapKeys]
    rw [Elixir.Zeroconf.Bonjour.Machine.Mux.«collect_eof_deliveries/3».eq_def]
    simp [Erlang.lists.«reverse/1»]
  have hs1 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m0
      (.tuple #[.atom "register_record", .atom "r1",
        .map [(.atom "flags", .integer 32), (.atom "interface_index", .integer 0),
          (.atom "fullname", .bitstring ⟨#[100, 117, 112, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "rr_type", .integer 1), (.atom "rr_class", .integer 1),
          (.atom "rdata", .bitstring ⟨#[10, 0, 0, 1]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "ttl", .integer 60)]]) =
      .ok (.tuple #[m1, Lynx.Term.list [.tuple #[.atom "send",
        bin ((u32BeBytes 1 ++ u32BeBytes dupRecBody.length ++ u32BeBytes 4 ++ u32BeBytes 2 ++ [0, 0, 0, 0, 0, 0, 0, 1] ++ u32BeBytes 0) ++ dupRecBody)]]]) := by
    simp [m0, m1, muxStd, op_r1_0, rec0, claim0, rc1, zctx,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_register_record/3»,
      valid_scope_32, unique_flag_32, norm_dupLocal, hnc0, enc_dup_rec_payload,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
      validate_ipc_flags_4_nil,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
      Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
      Erlang.erlang.«is_map_key/2», tryWith_andAlso_false,
      Erlang.maps.«put/3», Erlang.maps.«update/3»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup,
      integerSegment_u64_1, hw_r1_e]
  have hs2 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m1
      (.tuple #[.atom "register_record", .atom "r2",
        .map [(.atom "flags", .integer 16), (.atom "interface_index", .integer 0),
          (.atom "fullname", .bitstring ⟨#[115, 104, 97, 114, 101, 100, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "rr_type", .integer 1), (.atom "rr_class", .integer 1),
          (.atom "rdata", .bitstring ⟨#[10, 0, 0, 1]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "ttl", .integer 120)]]) =
      .ok (.tuple #[m2, Lynx.Term.list [.tuple #[.atom "send",
        bin ((u32BeBytes 1 ++ u32BeBytes sharedRecBody.length ++ u32BeBytes 4 ++ u32BeBytes 2 ++ [0, 0, 0, 0, 0, 0, 0, 2] ++ u32BeBytes 1) ++ sharedRecBody)]]]) := by
    simp [m1, m2, muxStd, op_r1_0, op_r2_0, rec0, rec1, claim0, claim1, rc1, rc2, zctx,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_register_record/3»,
      valid_scope_16, unique_flag_16, norm_sharedLocal, hnc1, enc_shared_rec_payload,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
      validate_ipc_flags_4_nil,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
      Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
      Erlang.erlang.«is_map_key/2», tryWith_andAlso_false,
      Erlang.maps.«put/3», Erlang.maps.«update/3»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup,
      integerSegment_u64_2, hw_r2_e, cmp_ctx2_ctx1]
  have hs3 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m2
      (.tuple #[.atom "update_record", .atom "r1",
        .map [(.atom "flags", .integer 0),
          (.atom "rdata", .bitstring ⟨#[10, 0, 0, 2]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "ttl", .integer 60)]]) =
      .ok (.tuple #[m3, Lynx.Term.list [.tuple #[.atom "send",
        bin ((u32BeBytes 1 ++ u32BeBytes upd1Body.length ++ u32BeBytes 4 ++ u32BeBytes 11 ++ [0, 0, 0, 0, 0, 0, 0, 3] ++ u32BeBytes 0) ++ upd1Body)]]]) := by
    simp [m2, m3, muxStd, op_r1_0, op_r1_u, op_r2_0, rc1, rc2, u1,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_update_record/3»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«fetch_record_target/2»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
      validate_ipc_flags_4_nil,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
      Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
      Erlang.maps.«put/3», Erlang.maps.«update/3», Erlang.maps.«find/2»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup,
      integerSegment_u64_3, enc_upd1_payload, hw_u1a_e]
  have hs4 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m3
      (.tuple #[.atom "update_record", .atom "r1",
        .map [(.atom "flags", .integer 0),
          (.atom "rdata", .bitstring ⟨#[10, 0, 0, 3]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "ttl", .integer 90)]]) =
      .ok (.tuple #[m3, Lynx.Term.list [.tuple #[.atom "send",
        bin ((u32BeBytes 1 ++ u32BeBytes upd2Body.length ++ u32BeBytes 4 ++ u32BeBytes 11 ++ [0, 0, 0, 0, 0, 0, 0, 3] ++ u32BeBytes 0) ++ upd2Body)]]]) := by
    simp [m3, muxStd, op_r1_u, op_r2_0, rc1, rc2, u1,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_update_record/3»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«fetch_record_target/2»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
      validate_ipc_flags_4_nil,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
      Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
      Erlang.maps.«find/2»,
      Lynx.Term.getMapKeys, Lynx.Term.mapLookup,
      enc_upd2_payload, hw_u1b_e]
    rfl
  have hs5 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m3
      (.tuple #[.atom "update_record", .atom "r2",
        .map [(.atom "flags", .integer 0),
          (.atom "rdata", .bitstring ⟨#[10, 0, 0, 2]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "ttl", .integer 60)]]) =
      .ok (.tuple #[m5, Lynx.Term.list [.tuple #[.atom "send",
        bin ((u32BeBytes 1 ++ u32BeBytes upd1Body.length ++ u32BeBytes 4 ++ u32BeBytes 11 ++ [0, 0, 0, 0, 0, 0, 0, 4] ++ u32BeBytes 1) ++ upd1Body)]]]) := by
    simp [m3, m5, muxStd, op_r1_u, op_r2_0, op_r2_u, rc1, rc2, u1, u2,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_update_record/3»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«fetch_record_target/2»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
      validate_ipc_flags_4_nil,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
      Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
      Erlang.maps.«put/3», Erlang.maps.«update/3», Erlang.maps.«find/2»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup,
      integerSegment_u64_4, enc_upd1_payload, hw_u2_e, cmp_ctx2_ctx1, cmp_ctx4_ctx3]
  have hs6 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m5
      (.tuple #[.atom "reply",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "datalen", .integer 0), (.atom "ipc_flags", .integer 0),
          (.atom "version", .integer 1), (.atom "op", .integer 73),
          (.atom "client_context", u1), (.atom "reg_index", .integer 0)],
        .tuple #[.atom "async_error", .map [(.atom "flags", .integer 0), (.atom "interface_index", .integer 0), (.atom "error", .integer ez2)]]]) =
      .ok (.tuple #[m5, Lynx.Term.list [.tuple #[.atom "deliver", .atom "r1", .tuple #[.atom "error", r2]]]]) := by
    simp [m5, muxStd, rc1, rc2, u1, u2,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_reply/3»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_record_update_error/3»,
      Erlang.maps.«find/2», Lynx.Term.getMapKeys, Lynx.Term.mapLookup,
      cmp_ctx3_ctx1, cmp_ctx3_ctx2, hr2]
  have hs7 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m5
      (.tuple #[.atom "reply",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "datalen", .integer 0), (.atom "ipc_flags", .integer 0),
          (.atom "version", .integer 1), (.atom "op", .integer 73),
          (.atom "client_context", u1), (.atom "reg_index", .integer 0)],
        .tuple #[.atom "async_error", .map [(.atom "flags", .integer 0), (.atom "interface_index", .integer 0), (.atom "error", .integer ez1)]]]) =
      .ok (.tuple #[m5, Lynx.Term.list [.tuple #[.atom "deliver", .atom "r1", .tuple #[.atom "error", r1]]]]) := by
    simp [m5, muxStd, rc1, rc2, u1, u2,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_reply/3»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_record_update_error/3»,
      Erlang.maps.«find/2», Lynx.Term.getMapKeys, Lynx.Term.mapLookup,
      cmp_ctx3_ctx1, cmp_ctx3_ctx2, hr1]
  have hs8 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m5
      (.tuple #[.atom "reply",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "datalen", .integer 0), (.atom "ipc_flags", .integer 0),
          (.atom "version", .integer 1), (.atom "op", .integer 73),
          (.atom "client_context", u2), (.atom "reg_index", .integer 0)],
        .tuple #[.atom "async_error", .map [(.atom "flags", .integer 0), (.atom "interface_index", .integer 0), (.atom "error", .integer ez1)]]]) =
      .ok (.tuple #[m5, Lynx.Term.list [.tuple #[.atom "deliver", .atom "r2", .tuple #[.atom "error", r1]]]]) := by
    simp [m5, muxStd, rc1, rc2, u1, u2,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_reply/3»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_record_update_error/3»,
      Erlang.maps.«find/2», Lynx.Term.getMapKeys, Lynx.Term.mapLookup,
      cmp_ctx4_ctx1, cmp_ctx4_ctx2, cmp_ctx4_ctx3, hr1]
  have hs9 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m5 (.tuple #[.atom "cancel", .atom "r1"]) =
      .ok (.tuple #[m9, Lynx.Term.list [.tuple #[.atom "send",
        bin [0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]]]) := by
    have hdel_pu :
        Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_optional_key/2»
          (.map [(u1, .tuple #[rc1, .atom "r1"]), (u2, .tuple #[rc2, .atom "r2"])]) u1 =
        .ok (.map [(u2, .tuple #[rc2, .atom "r2"])]) := by
      simp [Elixir.Zeroconf.Bonjour.Machine.Mux.«delete_optional_key/2», Erlang.maps.«remove/2», u1, u2]
      dsimp only [bin]
      simp
      exact cmp_ctx3_ctx4
    simp [m5, m9, muxStd, op_r1_u, op_r2_u, rec0, rec1, claim0, claim1, rc1, rc2, u1, u2, zctx,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_cancel/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«remove_operation/2»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
      validate_ipc_flags_4_nil,
      Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
      Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
      Erlang.maps.«update/3», Erlang.maps.«find/2», Erlang.maps.«remove/2»,
      Lynx.Term.getMapKeys, Lynx.Term.mapPut, Lynx.Term.mapLookup,
      zero_eq_nil_false, hrem_p, hrem_w0, hrm_claim0, hdel_order, drop_children_nil,
      cmp_ctx1_ctx2, hdel_pu]
  have hs10 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m9
      (.tuple #[.atom "reply",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "datalen", .integer 0), (.atom "ipc_flags", .integer 0),
          (.atom "version", .integer 1), (.atom "op", .integer 73),
          (.atom "client_context", u1), (.atom "reg_index", .integer 0)],
        .tuple #[.atom "async_error", .map [(.atom "flags", .integer 0), (.atom "interface_index", .integer 0), (.atom "error", .integer ez1)]]]) =
      .ok (.tuple #[m9, .nil]) := by
    simp [m9, muxStd, rc2, u1, u2,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_reply/3»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_record_update_error/3»,
      Erlang.maps.«find/2», Lynx.Term.getMapKeys, Lynx.Term.mapLookup,
      cmp_ctx3_ctx2, cmp_ctx3_ctx4]
  have hs11 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m9 (.atom "eof") =
      .ok (.tuple #[m11, Lynx.Term.list [.tuple #[.atom "deliver", .atom "r2", .tuple #[.atom "error", .atom "closed"]]]]) := by
    simp [m9, m11, muxStd, op_r2_u, rc2,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»,
      Elixir.Zeroconf.Bonjour.Machine.Mux.«handle_eof/1»,
      Erlang.lists.«reverse/1», list_append_nil_left,
      Erlang.maps.«update/3», Lynx.Term.getMapKeys, Lynx.Term.mapPut,
      hcoll1]
  have hs12 : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2» m11
      (.tuple #[.atom "reply",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "datalen", .integer 0), (.atom "ipc_flags", .integer 0),
          (.atom "version", .integer 1), (.atom "op", .integer 73),
          (.atom "client_context", u2), (.atom "reg_index", .integer 0)],
        .tuple #[.atom "async_error", .map [(.atom "flags", .integer 0), (.atom "interface_index", .integer 0), (.atom "error", .integer ez1)]]]) =
      .ok (.tuple #[m11, .nil]) := by
    simp [m11, muxStd, Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2», Lynx.Term.getMapKeys]
  simp only [Elixir.Zeroconf.Bonjour.MuxLawsTest.«record_update_preserves_delayed_errors_and_isolates_cancel:ensures/2»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«flag_unique/0»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«flag_shared/0»,
    pure, Except.pure, bind, Except.bind]
  have hs1' : Elixir.Zeroconf.Bonjour.Machine.Mux.«step/2»
      (.map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
        (.atom "claims", .nil), (.atom "next_context_id", .integer 1),
        (.atom "next_reg_index", .integer 0), (.atom "op_order", .nil),
        (.atom "operations", .map []), (.atom "pending_sync_ack", .atom "nil"),
        (.atom "pending_updates", .map []), (.atom "phase", .atom "connected"),
        (.atom "records", .map []), (.atom "refs", .map [])])
      (.tuple #[.atom "register_record", .atom "r1",
        .map [(.atom "flags", .integer 32), (.atom "interface_index", .integer 0),
          (.atom "fullname", .bitstring ⟨#[100, 117, 112, 46, 108, 111, 99, 97, 108, 46]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "rr_type", .integer 1), (.atom "rr_class", .integer 1),
          (.atom "rdata", .bitstring ⟨#[10, 0, 0, 1]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)),
          (.atom "ttl", .integer 60)]]) =
      .ok (.tuple #[m1, Lynx.Term.list [.tuple #[.atom "send",
        bin ((u32BeBytes 1 ++ u32BeBytes dupRecBody.length ++ u32BeBytes 4 ++ u32BeBytes 2 ++ [0, 0, 0, 0, 0, 0, 0, 1] ++ u32BeBytes 0) ++ dupRecBody)]]]) := hs1
  have hgk_m3 :
      Lynx.Term.getMapKeys [.atom "__struct__", .atom "next_context_id"] m3 =
        [.atom "Elixir.Zeroconf.Bonjour.Machine.Mux", .integer 4] := rfl
  have hgk_m11 :
      Lynx.Term.getMapKeys [.atom "__struct__", .atom "pending_updates", .atom "phase"] m11 =
        [.atom "Elixir.Zeroconf.Bonjour.Machine.Mux", .map [], .atom "closed"] := rfl
  rw [hs1']; simp only [Lynx.Term.list]
  rw [hs2]; simp only [Lynx.Term.list, List.append_assoc, List.cons_append, List.nil_append, hw_r1_t, hw_r2_t, getMapKeys_hdr_ctx]
  rw [hs3]; simp only [Lynx.Term.list, hgk_m3]
  rw [hs4]; simp only [Lynx.Term.list, hgk_m3]
  rw [hs5]; simp only [Lynx.Term.list, List.append_assoc, List.cons_append, List.nil_append, hw_u1a_t, hw_u1b_t, hw_u2_t, getMapKeys_hdr_ctx]
  rw [hs6]; simp only [Lynx.Term.list]
  rw [hs7]; simp only [Lynx.Term.list]
  rw [hs8]; simp only [Lynx.Term.list]
  rw [hs9]; simp only [Lynx.Term.list]
  rw [hs10]; simp only
  rw [hs11]; simp only [Lynx.Term.list, hgk_m11]
  rw [hs12]; simp only
  simp [hr1, hr2]
  exact ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩

end MuxProofs

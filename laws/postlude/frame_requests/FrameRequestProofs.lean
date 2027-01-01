module

public import Lynx
public import Elixir.Zeroconf.Bonjour.Wire.Header
public import Elixir.Zeroconf.Bonjour.Wire.Frame
public import Elixir.Zeroconf.Bonjour.WireLawsTest

@[expose] public section

namespace FrameRequestProofs

private def bin (bs : List UInt8) : Lynx.Term :=
  .bitstring ⟨bs.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)

@[simp] private theorem is_binary_bin (bs : List UInt8) :
    Erlang.erlang.«is_binary/1» (bin bs) = .ok Lynx.Term.true := rfl

@[simp] private theorem byte_size_bin (bs : List UInt8) :
    Erlang.erlang.«byte_size/1» (bin bs) = .ok (.integer bs.length) := by
  simp [bin, Erlang.erlang.«byte_size/1», ByteArray.size]

private theorem binarySegment_all_bin (bs : List UInt8) :
    Lynx.Term.Bitstring.binarySegment (bin bs) (.atom "all") 8 = .ok (bin bs) :=
  Lynx.Term.Bitstring.binarySegment_aligned ⟨bs.toArray⟩

private theorem binarySegment_exact8 (ctx : List UInt8) (hctx : ctx.length = 8) :
    Lynx.Term.Bitstring.binarySegment (bin ctx) (.integer 8) 8 = .ok (bin ctx) := by
  have hctx_sz : (ByteArray.mk ctx.toArray).size = 8 := by simp [ByteArray.size, hctx]
  have hbits : 8 * 8 ≤ Lynx.Term.Bitstring.bitSize ⟨ctx.toArray⟩ 0 := by
    simp [Lynx.Term.Bitstring.bitSize, hctx_sz]
  have hlen : (Lynx.Term.Bitstring.toBits ⟨ctx.toArray⟩ 0).length = 64 := by
    rw [Lynx.Term.Bitstring.toBits_length_aligned, hctx_sz]
  simp [bin, Lynx.Term.Bitstring.binarySegment, hbits,
    List.take_of_length_le (show (Lynx.Term.Bitstring.toBits ⟨ctx.toArray⟩ 0).length ≤ 64 by omega),
    Lynx.Term.Bitstring.ofBits_toBits_aligned]

private theorem append_bin (a b : List UInt8) :
    Lynx.Term.Bitstring.append (bin a) (bin b) = .ok (bin (a ++ b)) := by
  simp [bin, Lynx.Term.Bitstring.append_bytes]

private def u32BeBytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat ((n / 16777216) % 256),
   UInt8.ofNat ((n / 65536) % 256),
   UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat (n % 256)]

private def u16BeBytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat (n % 256)]

private theorem ui8_ofNat_toNat (x : Nat) (hx : x < 256) : (UInt8.ofNat x).toNat = x := by
  change (BitVec.ofNat 8 x).toNat = x
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hx

private theorem u32BeBytes_foldl (n : Nat) (hn : n < 2 ^ 32) :
    (u32BeBytes n).foldl (fun value byte => value * 256 + byte.toNat) 0 = n := by
  simp only [u32BeBytes, List.foldl_cons, List.foldl_nil,
    ui8_ofNat_toNat ((n / 16777216) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 65536) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat ((n / 256) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat (n % 256) (Nat.mod_lt _ (by decide))]
  omega

private theorem u16BeBytes_foldl (n : Nat) (hn : n < 2 ^ 16) :
    (u16BeBytes n).foldl (fun value byte => value * 256 + byte.toNat) 0 = n := by
  simp only [u16BeBytes, List.foldl_cons, List.foldl_nil,
    ui8_ofNat_toNat ((n / 256) % 256) (Nat.mod_lt _ (by decide)),
    ui8_ofNat_toNat (n % 256) (Nat.mod_lt _ (by decide))]
  omega

private theorem mod256_div_pow_mod2 (m k : Nat) (hk : k < 8) :
    (m % 256) / 2 ^ k % 2 = m / 2 ^ k % 2 := by
  have h256 : 256 = 2 ^ (8 - k) * 2 ^ k := by
    have hsum : 8 - k + k = 8 := by omega
    rw [← Nat.pow_add, hsum]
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

private theorem integerBits_big_16_eq_toBits (n : Nat) :
    Lynx.Term.Bitstring.integerBits (n : Int) 16 Bool.false =
      Lynx.Term.Bitstring.toBits ⟨(u16BeBytes n).toArray⟩ 0 := by
  apply List.ext_getElem
  · rw [Lynx.Term.Bitstring.integerBits_length, Lynx.Term.Bitstring.toBits_length_aligned]; rfl
  · intro i h1 _
    simp only [Lynx.Term.Bitstring.integerBits_length] at h1
    simp only [Lynx.Term.Bitstring.integerBits, Lynx.Term.Bitstring.toBits,
      List.getElem_map, List.getElem_range, Bool.false_eq_true, ↓reduceIte]
    have hidx : i / 8 < (ByteArray.mk (u16BeBytes n).toArray).size := by change i / 8 < 2; omega
    rw [getElem!_pos _ (i / 8) hidx, ← Int.natCast_shiftRight]
    have hmod : (((n >>> (16 - 1 - i) : Nat) : Int) % 2 == 1) =
        decide ((n / 2 ^ (15 - i)) % 2 = 1) := by
      rw [show 16 - 1 - i = 15 - i by omega, Nat.shiftRight_eq_div_pow]
      change ((Int.ofNat (n / 2 ^ (15 - i) % 2)) == Int.ofNat 1) = _
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨Int.ofNat.inj, congrArg Int.ofNat⟩
    rw [hmod]
    have hq : i / 8 = 0 ∨ i / 8 = 1 := by omega
    have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
    have hk : 7 - i % 8 < 8 := by omega
    rcases hq with hq | hq
    · have hpow : 15 - i = 8 + (7 - i % 8) := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u16BeBytes, List.getElem_toArray, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk,
        Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, hpow]
    · have hpow : 15 - i = 7 - i % 8 := by omega
      simp only [hq, ByteArray.getElem_eq_getElem_data, u16BeBytes, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]
      rw [ui8_msb_eq _ _ (Nat.mod_lt _ (by decide)) hr, mod256_div_pow_mod2 _ _ hk, hpow]

private theorem integerSegment_u32_big (n : Nat) :
    Lynx.Term.Bitstring.integerSegment (.integer n) (.integer 32) 1 Bool.false =
      .ok (bin (u32BeBytes n)) := by
  simp only [Lynx.Term.Bitstring.integerSegment, bin]
  change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (n : Int) 32 Bool.false)) = _
  rw [integerBits_big_32_eq_toBits, Lynx.Term.Bitstring.ofBits_toBits_aligned]

private theorem integerSegment_u16_big (n : Nat) :
    Lynx.Term.Bitstring.integerSegment (.integer n) (.integer 16) 1 Bool.false =
      .ok (bin (u16BeBytes n)) := by
  simp only [Lynx.Term.Bitstring.integerSegment, bin]
  change Except.ok (Lynx.Term.Bitstring.ofBits (Lynx.Term.Bitstring.integerBits (n : Int) 16 Bool.false)) = _
  rw [integerBits_big_16_eq_toBits, Lynx.Term.Bitstring.ofBits_toBits_aligned]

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

private theorem matchInteger_byte_bin (b : UInt8) (bs : List UInt8) :
    Lynx.Term.Bitstring.matchInteger (bin (b :: bs)) (.integer 8) 1 Bool.false Bool.false =
      some (.integer b.toNat, bin bs) :=
  Lynx.Term.Bitstring.matchInteger_byte b bs (Lynx.Term.Bitstring.valid_aligned _)

private theorem matchEnd_cons (b : UInt8) (rest : List UInt8) :
    Lynx.Term.Bitstring.matchEnd (bin (b :: rest)) = Bool.false := by
  simp only [bin, Lynx.Term.Bitstring.matchEnd, Lynx.Term.Bitstring.bitSize]
  have hsz : (ByteArray.mk (b :: rest).toArray).size = rest.length + 1 := by simp [ByteArray.size]
  simp [hsz]

private theorem match_u32_big (n : Nat) (tail : List UInt8) (hn : n < 2 ^ 32) :
    Lynx.Term.Bitstring.matchInteger (bin (u32BeBytes n ++ tail)) (.integer 32) 1 Bool.false Bool.false =
      some (.integer n, bin tail) := by
  have h := Lynx.Term.Bitstring.matchInteger_bytes (u32BeBytes n) tail (Lynx.Term.Bitstring.valid_aligned _) 32 (by simp [u32BeBytes])
  rw [u32BeBytes_foldl n hn] at h; exact h

private theorem match_u16_big (n : Nat) (tail : List UInt8) (hn : n < 2 ^ 16) :
    Lynx.Term.Bitstring.matchInteger (bin (u16BeBytes n ++ tail)) (.integer 16) 1 Bool.false Bool.false =
      some (.integer n, bin tail) := by
  have h := Lynx.Term.Bitstring.matchInteger_bytes (u16BeBytes n) tail (Lynx.Term.Bitstring.valid_aligned _) 16 (by simp [u16BeBytes])
  rw [u16BeBytes_foldl n hn] at h; exact h

private theorem nul_free_find_nul (s : List UInt8) (tail : List UInt8) (idx : Nat)
    (hnf : Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin s) = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«find_nul/2» (bin (s ++ (0 : UInt8) :: tail)) (.integer idx) =
      .ok (.tuple #[.atom "found", .integer (idx + s.length)]) := by
  induction s generalizing idx with
  | nil =>
    simp only [List.nil_append, List.length_nil]
    rw [Elixir.Zeroconf.Bonjour.Wire.Frame.«find_nul/2»]
    have hmi := matchInteger_byte_bin (0 : UInt8) tail
    have hmt := matchTail_aligned tail
    simp [hmi, hmt, Lynx.Term.Bitstring.extract]
  | cons b rest ih =>
    cases hb : b.toNat with
    | zero =>
      rw [Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1»] at hnf
      have hmi := matchInteger_byte_bin b rest
      have hmt := matchTail_aligned rest
      simp [hmi, hb, hmt, matchEnd_cons, Lynx.Term.Bitstring.extract] at hnf
    | succ m =>
      have hnf_rest : Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin rest) = .ok Lynx.Term.true := by
        rw [Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1»] at hnf
        have hmi := matchInteger_byte_bin b rest
        have hmt := matchTail_aligned rest
        simp [hmi, hb, hmt, matchEnd_cons, Lynx.Term.Bitstring.extract] at hnf
        exact hnf
      rw [List.cons_append, Elixir.Zeroconf.Bonjour.Wire.Frame.«find_nul/2»]
      have hmi := matchInteger_byte_bin b (rest ++ (0 : UInt8) :: tail)
      have hmt := matchTail_aligned (rest ++ (0 : UInt8) :: tail)
      have hidx : ((idx : Int) + 1) = ((idx + 1 : Nat) : Int) := by omega
      simp only [hmi, hb, hmt, Lynx.Term.Bitstring.extract, Erlang.erlang.«+/2», bind, Except.bind, hidx]
      rw [ih (idx + 1) hnf_rest]
      have hsum : ((idx + 1 : Nat) : Int) + (rest.length : Int) = (idx : Int) + ((rest.length + 1 : Nat) : Int) := by omega
      have hlen_c : (b :: rest).length = rest.length + 1 := rfl
      rw [hlen_c]
      simpa [Int.natCast_add] using
        congrArg (fun x : Int => (Except.ok (Lynx.Term.tuple #[.atom "found", .integer x]) : Except Lynx.Exception Lynx.Term)) hsum

private theorem take_cstring_nul_free (s tail : List UInt8)
    (hnf : Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin s) = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«take_cstring/1» (bin (s ++ (0 : UInt8) :: tail)) =
      .ok (.tuple #[.atom "ok", bin s, bin tail]) := by
  have hfn := nul_free_find_nul s tail 0 hnf
  simp only [Int.ofNat_zero, Int.zero_add] at hfn
  have hmb := matchBinary_prefix (s ++ (0 : UInt8) :: tail) s.length (by simp)
  have htake : (s ++ (0 : UInt8) :: tail).take s.length = s := by
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  have hdrop : (s ++ (0 : UInt8) :: tail).drop s.length = (0 : UInt8) :: tail := by
    rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
  rw [htake, hdrop] at hmb
  have hmi0 := matchInteger_byte_bin (0 : UInt8) tail
  have hmt := matchTail_aligned tail
  simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«take_cstring/1», hfn, hmb, hmi0, hmt,
    Lynx.Term.Bitstring.extract]

private theorem integerSegment_u32_1 :
    Lynx.Term.Bitstring.integerSegment (.integer 1) (.integer 32) 1 Bool.false =
      .ok (bin (u32BeBytes 1)) := rfl

private theorem integerSegment_u16_1 :
    Lynx.Term.Bitstring.integerSegment (.integer 1) (.integer 16) 1 Bool.false =
      .ok (bin (u16BeBytes 1)) := rfl

private theorem integerSegment_zero_byte :
    Lynx.Term.Bitstring.integerSegment (.integer 0) (.integer 8) 1 Bool.false = .ok (bin [0]) := rfl

private theorem validate_ipc_flags_4_nil :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«validate_ipc_flags/2» (.integer 4) (.atom "nil") =
      .ok (.atom "ok") := rfl

private theorem validate_ipc_flags_0_nil :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«validate_ipc_flags/2» (.integer 0) (.atom "nil") =
      .ok (.atom "ok") := rfl

private theorem strip_ctrl_path_false (bs : List UInt8) (fn : Int) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«strip_ctrl_path/3» (bin bs) (.integer fn) (.atom "false") =
      .ok (.tuple #[.atom "ok", bin bs]) := by
  simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«strip_ctrl_path/3»]

private theorem decode_frame_req (wire body : List UInt8) (fn opn : Int) (cb : List UInt8)
    (rn : Int) (req : Lynx.Term)
    (hop : opn < 64)
    (htake :
      Elixir.Zeroconf.Bonjour.Wire.Header.«take/1» (bin wire) =
      .ok (.tuple #[.atom "ok",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "version", .integer 1),
          (.atom "datalen", .integer body.length),
          (.atom "ipc_flags", .integer fn),
          (.atom "op", .integer opn),
          (.atom "client_context", bin cb),
          (.atom "reg_index", .integer rn)],
        bin body]))
    (hdec : Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2» (.integer opn) (bin body) =
      .ok (.tuple #[.atom "ok", req])) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_frame/1» (bin wire) =
      .ok (.tuple #[.atom "ok",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "version", .integer 1),
          (.atom "datalen", .integer body.length),
          (.atom "ipc_flags", .integer fn),
          (.atom "op", .integer opn),
          (.atom "client_context", bin cb),
          (.atom "reg_index", .integer rn)],
        req]) := by
  have hnot_ge64 : ¬ (64 : Int) ≤ opn := by omega
  have htake' :
      Elixir.Zeroconf.Bonjour.Wire.Header.«take/1»
        (.bitstring ⟨wire.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) =
      .ok (.tuple #[.atom "ok",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "version", .integer 1),
          (.atom "datalen", .integer body.length),
          (.atom "ipc_flags", .integer fn),
          (.atom "op", .integer opn),
          (.atom "client_context", bin cb),
          (.atom "reg_index", .integer rn)],
        bin body]) := htake
  show Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_frame/1»
      (.bitstring ⟨wire.toArray⟩ 0 (Lynx.Term.Bitstring.valid_aligned _)) = _
  rw [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_frame/1»]
  dsimp only
  rw [htake']
  simp only [pure, Except.pure, bind, Except.bind]
  simp [Lynx.Term.getMapKeys, byte_size_bin, hnot_ge64,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request/2»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request/3»,
    strip_ctrl_path_false, is_binary_bin, hdec]

private theorem wrap_frame_bytes (opn fn rn : Nat) (ctx body : List UInt8)
    (ho : opn < 2 ^ 32) (hf : fn < 2 ^ 32) (hr : rn < 2 ^ 32)
    (hctx : ctx.length = 8) (hbody : body.length < 2 ^ 32) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5»
      (.integer opn) (.integer fn) (bin ctx) (.integer rn) (bin body) =
      .ok (.tuple #[.atom "ok",
        bin ((u32BeBytes 1 ++ u32BeBytes body.length ++ u32BeBytes fn ++ u32BeBytes opn ++ ctx ++ u32BeBytes rn) ++ body)]) := by
  have hctx_seg := binarySegment_exact8 ctx hctx
  have hdmax : (body.length : Int) ≤ 4294967295 := by omega
  have hfmax : (fn : Int) ≤ 4294967295 := by omega
  have homax : (opn : Int) ≤ 4294967295 := by omega
  have hrmax : (rn : Int) ≤ 4294967295 := by omega
  simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«version/0»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«encode/1»,
    Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin, byte_size_bin,
    hctx, hdmax, hfmax, homax, hrmax, integerSegment_u32_1, integerSegment_u32_big, hctx_seg,
    binarySegment_all_bin, append_bin, Except.bind, List.append_assoc]

private theorem header_take_wrapped (opn fn rn : Nat) (ctx body : List UInt8)
    (ho : opn < 2 ^ 32) (hf : fn < 2 ^ 32) (hr : rn < 2 ^ 32)
    (hctx : ctx.length = 8) (hbody : body.length < 2 ^ 32) :
    Elixir.Zeroconf.Bonjour.Wire.Header.«take/1»
      (bin ((u32BeBytes 1 ++ u32BeBytes body.length ++ u32BeBytes fn ++ u32BeBytes opn ++ ctx ++ u32BeBytes rn) ++ body)) =
      .ok (.tuple #[.atom "ok",
        .map [(.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Wire.Header"),
          (.atom "version", .integer 1),
          (.atom "datalen", .integer body.length),
          (.atom "ipc_flags", .integer fn),
          (.atom "op", .integer opn),
          (.atom "client_context", bin ctx),
          (.atom "reg_index", .integer rn)],
        bin body]) := by
  let s4 : List UInt8 := u32BeBytes rn ++ body
  let s3 : List UInt8 := ctx ++ s4
  let s2 : List UInt8 := u32BeBytes opn ++ s3
  let s1 : List UInt8 := u32BeBytes fn ++ s2
  let s0 : List UInt8 := u32BeBytes body.length ++ s1
  let joined : List UInt8 := u32BeBytes 1 ++ s0
  have hjoin : (u32BeBytes 1 ++ u32BeBytes body.length ++ u32BeBytes fn ++ u32BeBytes opn ++ ctx ++ u32BeBytes rn) ++ body = joined := by
    simp [joined, s0, s1, s2, s3, s4, List.append_assoc]
  rw [hjoin]
  have hnot_lt28 : ¬ (joined.length : Int) < 28 := by
    simp [joined, s0, s1, s2, s3, s4, u32BeBytes, hctx]; omega
  have hmi0 := match_u32_big 1 s0 (by decide)
  have hmi1 := match_u32_big body.length s1 hbody
  have hmi2 := match_u32_big fn s2 hf
  have hmi3 := match_u32_big opn s3 ho
  have hmb : Lynx.Term.Bitstring.matchBinary (bin s3) (.integer 8) 8 = some (bin ctx, bin s4) := by
    have h := matchBinary_prefix s3 8 (by simp [s3, hctx])
    have ht : s3.take 8 = ctx := by
      rw [show s3 = ctx ++ s4 from rfl, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    have hd' : s3.drop 8 = s4 := by
      rw [show s3 = ctx ++ s4 from rfl, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [ht, hd'] at h; exact h
  have hmi4 := match_u32_big rn body hr
  rw [Elixir.Zeroconf.Bonjour.Wire.Header.«take/1»]
  simp [is_binary_bin, byte_size_bin, hnot_lt28]
  simp [joined, s0, s1, s2, s3, s4, hmi0, hmi1, hmi2, hmi3, hmb, hmi4, matchTail_aligned, Lynx.Term.Bitstring.extract]

private theorem encode_request_noerrsd_of_payload (req out : Lynx.Term) (opn : Nat) (rnTerm : Lynx.Term)
    (cb body : List UInt8)
    (henc_p : Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1» req =
      .ok (.tuple #[.atom "ok", .integer opn, bin body]))
    (hwrap : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer opn) (.integer 4)
      (bin cb) rnTerm (bin body) = .ok (.tuple #[.atom "ok", out])) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4» req (bin cb) rnTerm (.integer 4) =
      .ok (.tuple #[.atom "ok", out]) := by
  simp only [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
    validate_ipc_flags_4_nil, Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
    henc_p, bind, Except.bind, pure, Except.pure, hwrap]

private theorem encode_request_zero_of_payload (req out : Lynx.Term) (opn : Nat) (rnTerm : Lynx.Term)
    (cb body : List UInt8)
    (henc_p : Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1» req =
      .ok (.tuple #[.atom "ok", .integer opn, bin body]))
    (hwrap : Elixir.Zeroconf.Bonjour.Wire.Frame.«wrap_frame/5» (.integer opn) (.integer 0)
      (bin cb) rnTerm (bin body) = .ok (.tuple #[.atom "ok", out])) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4» req (bin cb) rnTerm (.integer 0) =
      .ok (.tuple #[.atom "ok", out]) := by
  simp only [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
    validate_ipc_flags_0_nil, Elixir.Zeroconf.Bonjour.Wire.Frame.«prepend_ctrl_path/2»,
    henc_p, bind, Except.bind, pure, Except.pure, hwrap]

private theorem normalize_txt_nonempty (b : UInt8) (rest : List UInt8) :
    Elixir.Zeroconf.Bonjour.Wire.Frame.«normalize_txt/1» (bin (b :: rest)) = .ok (bin (b :: rest)) := by
  simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«normalize_txt/1», bin]

-- 1. connection (op 1) and cancel (op 63)

theorem connection_and_cancel_roundtrip_and_datalen (ctx reg_index : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«connection_and_cancel_roundtrip_and_datalen:requires/2»
        ctx reg_index = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«connection_and_cancel_roundtrip_and_datalen:ensures/2»
        ctx reg_index = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«connection_and_cancel_roundtrip_and_datalen:requires/2»] at requires
  rcases requires with ⟨⟨⟨⟨hcb, hcsz⟩, hr⟩, hr0⟩, hrmax⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases reg_index <;> simp [Erlang.erlang.«is_integer/1»] at hr
  rename_i cbytes ctr cv r
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  subst hctr
  simp at hr0 hrmax
  simp [Erlang.erlang.«byte_size/1»] at hcsz
  obtain ⟨rn, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
  rcases cbytes with ⟨⟨cb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hr_lt : rn < 2 ^ 32 := by omega
  have hconn_p : Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1» (.atom "connection") =
      .ok (.tuple #[.atom "ok", .integer 1, bin []]) := rfl
  have hcan_p : Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1» (.atom "cancel") =
      .ok (.tuple #[.atom "ok", .integer 63, bin []]) := rfl
  have hconn_w := wrap_frame_bytes 1 0 rn cb [] (by decide) (by decide) hr_lt hclen (by decide)
  have hcan_w := wrap_frame_bytes 63 0 rn cb [] (by decide) (by decide) hr_lt hclen (by decide)
  have hconn_enc := encode_request_zero_of_payload _ _ _ _ _ _ hconn_p hconn_w
  have hcan_enc := encode_request_zero_of_payload _ _ _ _ _ _ hcan_p hcan_w
  have hconn_t := header_take_wrapped 1 0 rn cb [] (by decide) (by decide) hr_lt hclen (by decide)
  have hcan_t := header_take_wrapped 63 0 rn cb [] (by decide) (by decide) hr_lt hclen (by decide)
  have hconn_d : Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2» (.integer 1) (bin []) =
      .ok (.tuple #[.atom "ok", .atom "connection"]) := rfl
  have hcan_d : Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2» (.integer 63) (bin []) =
      .ok (.tuple #[.atom "ok", .atom "cancel"]) := rfl
  have hconn_df := decode_frame_req _ [] 0 1 cb rn _ (by omega) hconn_t hconn_d
  have hcan_df := decode_frame_req _ [] 0 63 cb rn _ (by omega) hcan_t hcan_d
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«connection_and_cancel_roundtrip_and_datalen:ensures/2»
      (bin cb) (.integer rn) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«connection_and_cancel_roundtrip_and_datalen:ensures/2»,
    pure, Except.pure, bind, Except.bind,
    hconn_enc, hconn_t, hconn_df, hcan_enc, hcan_t, hcan_df]
  simp [Lynx.Term.getMapKeys, byte_size_bin]

-- 2. reg_service with empty TXT (op 5)

theorem reg_service_empty_txt_canonical (ctx flags ifi name regtype domain host port : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_service_empty_txt_canonical:requires/8»
        ctx flags ifi name regtype domain host port = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_service_empty_txt_canonical:ensures/8»
        ctx flags ifi name regtype domain host port = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_service_empty_txt_canonical:requires/8»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hf⟩, hf0⟩, hfmax⟩, hi⟩, hi0⟩, himax⟩,
    hnb⟩, hnnf⟩, hrb⟩, hrnf⟩, hdb⟩, hdnf⟩, hhb⟩, hhnf⟩, hp⟩, hp0⟩, hpmax⟩, hlen⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases name <;> simp [Erlang.erlang.«is_binary/1»] at hnb
  cases regtype <;> simp [Erlang.erlang.«is_binary/1»] at hrb
  cases domain <;> simp [Erlang.erlang.«is_binary/1»] at hdb
  cases host <;> simp [Erlang.erlang.«is_binary/1»] at hhb
  cases port <;> simp [Erlang.erlang.«is_integer/1»] at hp
  rename_i cbytes ctr cv f ifv nbytes ntr nv rbytes rtr rv dbytes dtr dv hbytes htr hv pv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have hntr : ntr = 0 := by rcases ntr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hnb
  have hrtr : rtr = 0 := by rcases rtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hrb
  have hdtr : dtr = 0 := by rcases dtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hdb
  have hhtr : htr = 0 := by rcases htr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hhb
  subst hctr; subst hntr; subst hrtr; subst hdtr; subst hhtr
  simp at hf0 hfmax hi0 himax hp0 hpmax
  simp [Erlang.erlang.«byte_size/1»] at hcsz hlen
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  obtain ⟨pn, rfl⟩ := Int.eq_ofNat_of_zero_le hp0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases nbytes with ⟨⟨nb⟩⟩
  rcases rbytes with ⟨⟨rb⟩⟩
  rcases dbytes with ⟨⟨db⟩⟩
  rcases hbytes with ⟨⟨hb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have hp_lt : pn < 2 ^ 16 := by omega
  have hbody_lt : 17 + nb.length + rb.length + db.length + hb.length < 2 ^ 32 := by
    simp [ByteArray.size] at hlen; omega
  let ptTail : List UInt8 := u16BeBytes pn ++ u16BeBytes 1 ++ [(0 : UInt8)]
  let dTail : List UInt8 := hb ++ (0 : UInt8) :: ptTail
  let rTail : List UInt8 := db ++ (0 : UInt8) :: dTail
  let nTail : List UInt8 := rb ++ (0 : UInt8) :: rTail
  let body : List UInt8 := u32BeBytes fn ++ u32BeBytes in_ ++ nb ++ (0 : UInt8) :: nTail
  have hbody_len : body.length = 17 + nb.length + rb.length + db.length + hb.length := by
    simp [body, nTail, rTail, dTail, ptTail, u32BeBytes, u16BeBytes]; omega
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin nb) = .ok Lynx.Term.true at hnnf
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin rb) = .ok Lynx.Term.true at hrnf
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin db) = .ok Lynx.Term.true at hdnf
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin hb) = .ok Lynx.Term.true at hhnf
  have hnorm_empty : Elixir.Zeroconf.Bonjour.Wire.Frame.«normalize_txt/1» (bin []) = .ok (bin [0]) := rfl
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
        (.tuple #[.atom "reg_service", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_),
          (.atom "name", bin nb),
          (.atom "regtype", bin rb),
          (.atom "domain", bin db),
          (.atom "host", bin hb),
          (.atom "port", .integer pn),
          (.atom "txt_record", bin [])]]) =
      .ok (.tuple #[.atom "ok", .integer 5, bin body]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
      hnorm_empty, Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin, byte_size_bin,
      hfmax, himax, hpmax, hnnf, hrnf, hdnf, hhnf,
      integerSegment_u32_big, integerSegment_u16_1, integerSegment_u16_big, integerSegment_zero_byte,
      binarySegment_all_bin, append_bin, Except.bind, body, nTail, rTail, dTail, ptTail, List.append_assoc]
  have hwrap := wrap_frame_bytes 5 4 0 cb body (by decide) (by decide) (by decide) hclen (by omega)
  have henc := encode_request_noerrsd_of_payload _ _ _ (.integer 0) _ _ henc_payload hwrap
  have htake := header_take_wrapped 5 4 0 cb body (by decide) (by decide) (by decide) hclen (by omega)
  let s1 : List UInt8 := u32BeBytes in_ ++ nb ++ (0 : UInt8) :: nTail
  let s2 : List UInt8 := nb ++ (0 : UInt8) :: nTail
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin body) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin s1) := by
    rw [show body = u32BeBytes fn ++ s1 by simp [body, s1, List.append_assoc]]
    exact match_u32_big fn s1 hf_lt
  have hmi_i : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 32) 1 Bool.false Bool.false =
      some (.integer in_, bin s2) := by
    rw [show s1 = u32BeBytes in_ ++ s2 by simp [s1, s2, List.append_assoc]]
    exact match_u32_big in_ s2 hi_lt
  have hcs1 := take_cstring_nul_free nb nTail hnnf
  have hcs2 := take_cstring_nul_free rb rTail hrnf
  have hcs3 := take_cstring_nul_free db dTail hdnf
  have hcs4 := take_cstring_nul_free hb ptTail hhnf
  let pt1 : List UInt8 := u16BeBytes 1 ++ [(0 : UInt8)]
  have hmi_p : Lynx.Term.Bitstring.matchInteger (bin ptTail) (.integer 16) 1 Bool.false Bool.false =
      some (.integer pn, bin pt1) := by
    rw [show ptTail = u16BeBytes pn ++ pt1 by simp [ptTail, pt1, List.append_assoc]]
    exact match_u16_big pn pt1 hp_lt
  have hmi_tl := match_u16_big 1 [(0 : UInt8)] (by decide)
  have hmb_txt : Lynx.Term.Bitstring.matchBinary (bin [(0 : UInt8)]) (.integer 1) 8 =
      some (bin [(0 : UInt8)], bin []) := matchBinary_prefix [(0 : UInt8)] 1 (by decide)
  have hdec_pt : Elixir.Zeroconf.Bonjour.Wire.Frame.«take_port_and_txt/1» (bin ptTail) =
      .ok (.tuple #[.atom "ok", .integer pn, bin [(0 : UInt8)], bin []]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«take_port_and_txt/1»,
      hmi_p, pt1, hmi_tl, matchTail_aligned, hmb_txt, Lynx.Term.Bitstring.extract, byte_size_bin]
  have hdec_req :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2» (.integer 5) (bin body) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "reg_service", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_),
          (.atom "name", bin nb), (.atom "regtype", bin rb),
          (.atom "domain", bin db), (.atom "host", bin hb),
          (.atom "port", .integer pn), (.atom "txt_record", bin [(0 : UInt8)])]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2»,
      hmi_f, hmi_i, matchTail_aligned, Lynx.Term.Bitstring.extract, s2, hcs1, nTail, hcs2, rTail, hcs3, dTail, hcs4, hdec_pt]
  have hdec_frame := decode_frame_req _ body 4 5 cb 0 _ (by omega) htake hdec_req
  have hnil : Lynx.Term.bitstring ⟨#[]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _) = bin [] := rfl
  have hzero : Lynx.Term.bitstring ⟨#[0]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _) = bin [0] := rfl
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_service_empty_txt_canonical:ensures/8»
      (bin cb) (.integer fn) (.integer in_) (bin nb) (bin rb) (bin db) (bin hb) (.integer pn) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_service_empty_txt_canonical:ensures/8»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0», hnil, hzero,
    pure, Except.pure, bind, Except.bind, henc, htake, hdec_frame]
  simp [Lynx.Term.getMapKeys, byte_size_bin]

-- 3. reg_service with non-empty TXT (op 5)

theorem reg_service_nonempty_txt_roundtrip_and_datalen
    (ctx flags ifi name regtype domain host port txt_record : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_service_nonempty_txt_roundtrip_and_datalen:requires/9»
        ctx flags ifi name regtype domain host port txt_record = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_service_nonempty_txt_roundtrip_and_datalen:ensures/9»
        ctx flags ifi name regtype domain host port txt_record = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_service_nonempty_txt_roundtrip_and_datalen:requires/9»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hf⟩, hf0⟩, hfmax⟩, hi⟩, hi0⟩, himax⟩,
    hnb⟩, hnnf⟩, hrb⟩, hrnf⟩, hdb⟩, hdnf⟩, hhb⟩, hhnf⟩, hp⟩, hp0⟩, hpmax⟩, htb⟩, htmin⟩, htmax⟩, hlen⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases name <;> simp [Erlang.erlang.«is_binary/1»] at hnb
  cases regtype <;> simp [Erlang.erlang.«is_binary/1»] at hrb
  cases domain <;> simp [Erlang.erlang.«is_binary/1»] at hdb
  cases host <;> simp [Erlang.erlang.«is_binary/1»] at hhb
  cases port <;> simp [Erlang.erlang.«is_integer/1»] at hp
  cases txt_record <;> simp [Erlang.erlang.«is_binary/1»] at htb
  rename_i cbytes ctr cv f ifv nbytes ntr nv rbytes rtr rv dbytes dtr dv hbytes htr hv pv tbytes ttr tv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have hntr : ntr = 0 := by rcases ntr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hnb
  have hrtr : rtr = 0 := by rcases rtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hrb
  have hdtr : dtr = 0 := by rcases dtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hdb
  have hhtr : htr = 0 := by rcases htr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hhb
  have httr : ttr = 0 := by rcases ttr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at htb
  subst hctr; subst hntr; subst hrtr; subst hdtr; subst hhtr; subst httr
  simp at hf0 hfmax hi0 himax hp0 hpmax
  simp [Erlang.erlang.«byte_size/1»] at hcsz htmin htmax hlen
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  obtain ⟨pn, rfl⟩ := Int.eq_ofNat_of_zero_le hp0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases nbytes with ⟨⟨nb⟩⟩
  rcases rbytes with ⟨⟨rb⟩⟩
  rcases dbytes with ⟨⟨db⟩⟩
  rcases hbytes with ⟨⟨hb⟩⟩
  rcases tbytes with ⟨⟨tb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have htlen_ge1 : 1 ≤ tb.length := by simp [ByteArray.size] at htmin; omega
  have ht_lt : tb.length < 2 ^ 16 := by simp [ByteArray.size] at htmax; omega
  have hnot_tb_big : ¬ (65535 : Int) < (tb.length : Int) := by omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have hp_lt : pn < 2 ^ 16 := by omega
  have hbody_lt : 16 + nb.length + rb.length + db.length + hb.length + tb.length < 2 ^ 32 := by
    simp [ByteArray.size] at hlen; omega
  have hnorm_txt : Elixir.Zeroconf.Bonjour.Wire.Frame.«normalize_txt/1» (bin tb) = .ok (bin tb) := by
    cases tb with
    | nil => simp at htlen_ge1
    | cons b rest => exact normalize_txt_nonempty b rest
  let ptTail : List UInt8 := u16BeBytes pn ++ u16BeBytes tb.length ++ tb
  let dTail : List UInt8 := hb ++ (0 : UInt8) :: ptTail
  let rTail : List UInt8 := db ++ (0 : UInt8) :: dTail
  let nTail : List UInt8 := rb ++ (0 : UInt8) :: rTail
  let body : List UInt8 := u32BeBytes fn ++ u32BeBytes in_ ++ nb ++ (0 : UInt8) :: nTail
  have hbody_len : body.length = 16 + nb.length + rb.length + db.length + hb.length + tb.length := by
    simp [body, nTail, rTail, dTail, ptTail, u32BeBytes, u16BeBytes]; omega
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin nb) = .ok Lynx.Term.true at hnnf
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin rb) = .ok Lynx.Term.true at hrnf
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin db) = .ok Lynx.Term.true at hdnf
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin hb) = .ok Lynx.Term.true at hhnf
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
        (.tuple #[.atom "reg_service", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_),
          (.atom "name", bin nb), (.atom "regtype", bin rb),
          (.atom "domain", bin db), (.atom "host", bin hb),
          (.atom "port", .integer pn), (.atom "txt_record", bin tb)]]) =
      .ok (.tuple #[.atom "ok", .integer 5, bin body]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
      hnorm_txt, Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin, byte_size_bin,
      hnot_tb_big, hfmax, himax, hpmax, hnnf, hrnf, hdnf, hhnf,
      integerSegment_u32_big, integerSegment_u16_big, integerSegment_zero_byte,
      binarySegment_all_bin, append_bin, Except.bind, body, nTail, rTail, dTail, ptTail, List.append_assoc]
  have hwrap := wrap_frame_bytes 5 4 0 cb body (by decide) (by decide) (by decide) hclen (by omega)
  have henc := encode_request_noerrsd_of_payload _ _ _ (.integer 0) _ _ henc_payload hwrap
  have htake := header_take_wrapped 5 4 0 cb body (by decide) (by decide) (by decide) hclen (by omega)
  let s1 : List UInt8 := u32BeBytes in_ ++ nb ++ (0 : UInt8) :: nTail
  let s2 : List UInt8 := nb ++ (0 : UInt8) :: nTail
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin body) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin s1) := by
    rw [show body = u32BeBytes fn ++ s1 by simp [body, s1, List.append_assoc]]
    exact match_u32_big fn s1 hf_lt
  have hmi_i : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 32) 1 Bool.false Bool.false =
      some (.integer in_, bin s2) := by
    rw [show s1 = u32BeBytes in_ ++ s2 by simp [s1, s2, List.append_assoc]]
    exact match_u32_big in_ s2 hi_lt
  have hcs1 := take_cstring_nul_free nb nTail hnnf
  have hcs2 := take_cstring_nul_free rb rTail hrnf
  have hcs3 := take_cstring_nul_free db dTail hdnf
  have hcs4 := take_cstring_nul_free hb ptTail hhnf
  let pt1 : List UInt8 := u16BeBytes tb.length ++ tb
  have hmi_p : Lynx.Term.Bitstring.matchInteger (bin ptTail) (.integer 16) 1 Bool.false Bool.false =
      some (.integer pn, bin pt1) := by
    rw [show ptTail = u16BeBytes pn ++ pt1 by simp [ptTail, pt1, List.append_assoc]]
    exact match_u16_big pn pt1 hp_lt
  have hmi_tl := match_u16_big tb.length tb ht_lt
  have hmb_txt : Lynx.Term.Bitstring.matchBinary (bin tb) (.integer tb.length) 8 =
      some (bin tb, bin []) := by
    simpa [List.take_length, List.drop_length] using matchBinary_prefix tb tb.length (Nat.le_refl _)
  have hdec_pt : Elixir.Zeroconf.Bonjour.Wire.Frame.«take_port_and_txt/1» (bin ptTail) =
      .ok (.tuple #[.atom "ok", .integer pn, bin tb, bin []]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«take_port_and_txt/1»,
      hmi_p, pt1, hmi_tl, matchTail_aligned, hmb_txt, Lynx.Term.Bitstring.extract, byte_size_bin]
  have hdec_req :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2» (.integer 5) (bin body) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "reg_service", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_),
          (.atom "name", bin nb), (.atom "regtype", bin rb),
          (.atom "domain", bin db), (.atom "host", bin hb),
          (.atom "port", .integer pn), (.atom "txt_record", bin tb)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2»,
      hmi_f, hmi_i, matchTail_aligned, Lynx.Term.Bitstring.extract, s2, hcs1, nTail, hcs2, rTail, hcs3, dTail, hcs4, hdec_pt]
  have hdec_frame := decode_frame_req _ body 4 5 cb 0 _ (by omega) htake hdec_req
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_service_nonempty_txt_roundtrip_and_datalen:ensures/9»
      (bin cb) (.integer fn) (.integer in_) (bin nb) (bin rb) (bin db) (bin hb) (.integer pn) (bin tb) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«reg_service_nonempty_txt_roundtrip_and_datalen:ensures/9»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, hdec_frame]
  simp [Lynx.Term.getMapKeys, byte_size_bin]

-- 4. browse (op 6)

theorem browse_request_roundtrip_and_datalen (ctx reg_index flags ifi regtype domain : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«browse_request_roundtrip_and_datalen:requires/6»
        ctx reg_index flags ifi regtype domain = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«browse_request_roundtrip_and_datalen:ensures/6»
        ctx reg_index flags ifi regtype domain = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«browse_request_roundtrip_and_datalen:requires/6»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hr⟩, hr0⟩, hrmax⟩, hf⟩, hf0⟩, hfmax⟩,
    hi⟩, hi0⟩, himax⟩, hrb⟩, hrnf⟩, hdb⟩, hdnf⟩, hlen⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases reg_index <;> simp [Erlang.erlang.«is_integer/1»] at hr
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases regtype <;> simp [Erlang.erlang.«is_binary/1»] at hrb
  cases domain <;> simp [Erlang.erlang.«is_binary/1»] at hdb
  rename_i cbytes ctr cv r f ifv rbytes rtr rv dbytes dtr dv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have hrtr : rtr = 0 := by rcases rtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hrb
  have hdtr : dtr = 0 := by rcases dtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hdb
  subst hctr; subst hrtr; subst hdtr
  simp at hr0 hrmax hf0 hfmax hi0 himax
  simp [Erlang.erlang.«byte_size/1»] at hcsz hlen
  obtain ⟨rn, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases rbytes with ⟨⟨rb⟩⟩
  rcases dbytes with ⟨⟨db⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hr_lt : rn < 2 ^ 32 := by omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have hbody_lt : 10 + rb.length + db.length < 2 ^ 32 := by simp [ByteArray.size] at hlen; omega
  let body : List UInt8 := u32BeBytes fn ++ u32BeBytes in_ ++ rb ++ [(0 : UInt8)] ++ db ++ [(0 : UInt8)]
  have hbody_len : body.length = 10 + rb.length + db.length := by simp [body, u32BeBytes]; omega
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin rb) = .ok Lynx.Term.true at hrnf
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin db) = .ok Lynx.Term.true at hdnf
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
        (.tuple #[.atom "browse", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "regtype", bin rb), (.atom "domain", bin db)]]) =
      .ok (.tuple #[.atom "ok", .integer 6, bin body]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin,
      hfmax, himax, hrnf, hdnf, integerSegment_u32_big, integerSegment_zero_byte,
      binarySegment_all_bin, append_bin, Except.bind, body, List.append_assoc]
  have hwrap := wrap_frame_bytes 6 4 rn cb body (by decide) (by decide) hr_lt hclen (by omega)
  have henc := encode_request_noerrsd_of_payload _ _ _ _ _ _ henc_payload hwrap
  have htake := header_take_wrapped 6 4 rn cb body (by decide) (by decide) hr_lt hclen (by omega)
  let s1 : List UInt8 := u32BeBytes in_ ++ rb ++ (0 : UInt8) :: (db ++ [(0 : UInt8)])
  let s2 : List UInt8 := rb ++ (0 : UInt8) :: (db ++ [(0 : UInt8)])
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin body) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin s1) := by
    rw [show body = u32BeBytes fn ++ s1 by simp [body, s1, List.append_assoc]]
    exact match_u32_big fn s1 hf_lt
  have hmi_i : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 32) 1 Bool.false Bool.false =
      some (.integer in_, bin s2) := by
    rw [show s1 = u32BeBytes in_ ++ s2 by simp [s1, s2, List.append_assoc]]
    exact match_u32_big in_ s2 hi_lt
  have hcs1 := take_cstring_nul_free rb (db ++ [(0 : UInt8)]) hrnf
  have hcs2 := take_cstring_nul_free db [] hdnf
  have hdec_req :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2» (.integer 6) (bin body) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "browse", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "regtype", bin rb), (.atom "domain", bin db)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2»,
      hmi_f, hmi_i, matchTail_aligned, Lynx.Term.Bitstring.extract, s2, hcs1, hcs2]
  have hdec_frame := decode_frame_req _ body 4 6 cb rn _ (by omega) htake hdec_req
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«browse_request_roundtrip_and_datalen:ensures/6»
      (bin cb) (.integer rn) (.integer fn) (.integer in_) (bin rb) (bin db) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«browse_request_roundtrip_and_datalen:ensures/6»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, hdec_frame]
  simp [Lynx.Term.getMapKeys, byte_size_bin]

-- 5. resolve (op 7)

theorem resolve_request_roundtrip_and_datalen (ctx flags ifi name regtype domain : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«resolve_request_roundtrip_and_datalen:requires/6»
        ctx flags ifi name regtype domain = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«resolve_request_roundtrip_and_datalen:ensures/6»
        ctx flags ifi name regtype domain = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«resolve_request_roundtrip_and_datalen:requires/6»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hf⟩, hf0⟩, hfmax⟩,
    hi⟩, hi0⟩, himax⟩, hnb⟩, hnnf⟩, hrb⟩, hrnf⟩, hdb⟩, hdnf⟩, hlen⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases name <;> simp [Erlang.erlang.«is_binary/1»] at hnb
  cases regtype <;> simp [Erlang.erlang.«is_binary/1»] at hrb
  cases domain <;> simp [Erlang.erlang.«is_binary/1»] at hdb
  rename_i cbytes ctr cv f ifv nbytes ntr nv rbytes rtr rv dbytes dtr dv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have hntr : ntr = 0 := by rcases ntr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hnb
  have hrtr : rtr = 0 := by rcases rtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hrb
  have hdtr : dtr = 0 := by rcases dtr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hdb
  subst hctr; subst hntr; subst hrtr; subst hdtr
  simp at hf0 hfmax hi0 himax
  simp [Erlang.erlang.«byte_size/1»] at hcsz hlen
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases nbytes with ⟨⟨nb⟩⟩
  rcases rbytes with ⟨⟨rb⟩⟩
  rcases dbytes with ⟨⟨db⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have hbody_lt : 11 + nb.length + rb.length + db.length < 2 ^ 32 := by simp [ByteArray.size] at hlen; omega
  let rTail : List UInt8 := db ++ [(0 : UInt8)]
  let nTail : List UInt8 := rb ++ (0 : UInt8) :: rTail
  let body : List UInt8 := u32BeBytes fn ++ u32BeBytes in_ ++ nb ++ (0 : UInt8) :: nTail
  have hbody_len : body.length = 11 + nb.length + rb.length + db.length := by
    simp [body, nTail, rTail, u32BeBytes]; omega
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin nb) = .ok Lynx.Term.true at hnnf
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin rb) = .ok Lynx.Term.true at hrnf
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin db) = .ok Lynx.Term.true at hdnf
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
        (.tuple #[.atom "resolve", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "name", bin nb),
          (.atom "regtype", bin rb), (.atom "domain", bin db)]]) =
      .ok (.tuple #[.atom "ok", .integer 7, bin body]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin,
      hfmax, himax, hnnf, hrnf, hdnf, integerSegment_u32_big, integerSegment_zero_byte,
      binarySegment_all_bin, append_bin, Except.bind, body, nTail, rTail, List.append_assoc]
  have hwrap := wrap_frame_bytes 7 4 0 cb body (by decide) (by decide) (by decide) hclen (by omega)
  have henc := encode_request_noerrsd_of_payload _ _ _ (.integer 0) _ _ henc_payload hwrap
  have htake := header_take_wrapped 7 4 0 cb body (by decide) (by decide) (by decide) hclen (by omega)
  let s1 : List UInt8 := u32BeBytes in_ ++ nb ++ (0 : UInt8) :: nTail
  let s2 : List UInt8 := nb ++ (0 : UInt8) :: nTail
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin body) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin s1) := by
    rw [show body = u32BeBytes fn ++ s1 by simp [body, s1, List.append_assoc]]
    exact match_u32_big fn s1 hf_lt
  have hmi_i : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 32) 1 Bool.false Bool.false =
      some (.integer in_, bin s2) := by
    rw [show s1 = u32BeBytes in_ ++ s2 by simp [s1, s2, List.append_assoc]]
    exact match_u32_big in_ s2 hi_lt
  have hcs1 := take_cstring_nul_free nb nTail hnnf
  have hcs2 := take_cstring_nul_free rb rTail hrnf
  have hcs3 := take_cstring_nul_free db [] hdnf
  have hdec_req :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2» (.integer 7) (bin body) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "resolve", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "name", bin nb),
          (.atom "regtype", bin rb), (.atom "domain", bin db)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2»,
      hmi_f, hmi_i, matchTail_aligned, Lynx.Term.Bitstring.extract, s2, hcs1, nTail, hcs2, rTail, hcs3]
  have hdec_frame := decode_frame_req _ body 4 7 cb 0 _ (by omega) htake hdec_req
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«resolve_request_roundtrip_and_datalen:ensures/6»
      (bin cb) (.integer fn) (.integer in_) (bin nb) (bin rb) (bin db) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«resolve_request_roundtrip_and_datalen:ensures/6»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, hdec_frame]
  simp [Lynx.Term.getMapKeys, byte_size_bin]

-- 6. addrinfo (op 15)

theorem addrinfo_request_roundtrip_and_datalen (ctx flags ifi protocol hostname : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«addrinfo_request_roundtrip_and_datalen:requires/5»
        ctx flags ifi protocol hostname = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«addrinfo_request_roundtrip_and_datalen:ensures/5»
        ctx flags ifi protocol hostname = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«addrinfo_request_roundtrip_and_datalen:requires/5»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hf⟩, hf0⟩, hfmax⟩,
    hi⟩, hi0⟩, himax⟩, hp⟩, hp0⟩, hpmax⟩, hhb⟩, hhnf⟩, hlen⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases protocol <;> simp [Erlang.erlang.«is_integer/1»] at hp
  cases hostname <;> simp [Erlang.erlang.«is_binary/1»] at hhb
  rename_i cbytes ctr cv f ifv pv hbytes htr hv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have hhtr : htr = 0 := by rcases htr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hhb
  subst hctr; subst hhtr
  simp at hf0 hfmax hi0 himax hp0 hpmax
  simp [Erlang.erlang.«byte_size/1»] at hcsz hlen
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  obtain ⟨pn, rfl⟩ := Int.eq_ofNat_of_zero_le hp0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases hbytes with ⟨⟨hb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have hp_lt : pn < 2 ^ 32 := by omega
  have hbody_lt : 13 + hb.length < 2 ^ 32 := by simp [ByteArray.size] at hlen; omega
  let body : List UInt8 := u32BeBytes fn ++ u32BeBytes in_ ++ u32BeBytes pn ++ hb ++ [(0 : UInt8)]
  have hbody_len : body.length = 13 + hb.length := by simp [body, u32BeBytes]; omega
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin hb) = .ok Lynx.Term.true at hhnf
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
        (.tuple #[.atom "addrinfo", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "protocol", .integer pn),
          (.atom "hostname", bin hb)]]) =
      .ok (.tuple #[.atom "ok", .integer 15, bin body]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin,
      hfmax, himax, hpmax, hhnf, integerSegment_u32_big, integerSegment_zero_byte,
      binarySegment_all_bin, append_bin, Except.bind, body, List.append_assoc]
  have hwrap := wrap_frame_bytes 15 4 0 cb body (by decide) (by decide) (by decide) hclen (by omega)
  have henc := encode_request_noerrsd_of_payload _ _ _ (.integer 0) _ _ henc_payload hwrap
  have htake := header_take_wrapped 15 4 0 cb body (by decide) (by decide) (by decide) hclen (by omega)
  let s1 : List UInt8 := u32BeBytes in_ ++ u32BeBytes pn ++ hb ++ [(0 : UInt8)]
  let s2 : List UInt8 := u32BeBytes pn ++ hb ++ [(0 : UInt8)]
  let s3 : List UInt8 := hb ++ [(0 : UInt8)]
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin body) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin s1) := by
    rw [show body = u32BeBytes fn ++ s1 by simp [body, s1, List.append_assoc]]
    exact match_u32_big fn s1 hf_lt
  have hmi_i : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 32) 1 Bool.false Bool.false =
      some (.integer in_, bin s2) := by
    rw [show s1 = u32BeBytes in_ ++ s2 by simp [s1, s2, List.append_assoc]]
    exact match_u32_big in_ s2 hi_lt
  have hmi_p : Lynx.Term.Bitstring.matchInteger (bin s2) (.integer 32) 1 Bool.false Bool.false =
      some (.integer pn, bin s3) := by
    rw [show s2 = u32BeBytes pn ++ s3 by simp [s2, s3, List.append_assoc]]
    exact match_u32_big pn s3 hp_lt
  have hcs := take_cstring_nul_free hb [] hhnf
  have hdec_req :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2» (.integer 15) (bin body) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "addrinfo", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "protocol", .integer pn),
          (.atom "hostname", bin hb)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2»,
      hmi_f, hmi_i, hmi_p, matchTail_aligned, Lynx.Term.Bitstring.extract, s3, hcs]
  have hdec_frame := decode_frame_req _ body 4 15 cb 0 _ (by omega) htake hdec_req
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«addrinfo_request_roundtrip_and_datalen:ensures/5»
      (bin cb) (.integer fn) (.integer in_) (.integer pn) (bin hb) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«addrinfo_request_roundtrip_and_datalen:ensures/5»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, hdec_frame]
  simp [Lynx.Term.getMapKeys, byte_size_bin]

-- 7. query (op 8)

theorem query_request_roundtrip_and_datalen (ctx flags ifi name rr_type rr_class : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«query_request_roundtrip_and_datalen:requires/6»
        ctx flags ifi name rr_type rr_class = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«query_request_roundtrip_and_datalen:ensures/6»
        ctx flags ifi name rr_type rr_class = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«query_request_roundtrip_and_datalen:requires/6»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hf⟩, hf0⟩, hfmax⟩,
    hi⟩, hi0⟩, himax⟩, hnb⟩, hnnf⟩, ht⟩, ht0⟩, htmax⟩, hc⟩, hc0⟩, hcmax⟩, hlen⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases name <;> simp [Erlang.erlang.«is_binary/1»] at hnb
  cases rr_type <;> simp [Erlang.erlang.«is_integer/1»] at ht
  cases rr_class <;> simp [Erlang.erlang.«is_integer/1»] at hc
  rename_i cbytes ctr cv f ifv nbytes ntr nv rt rc
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  have hntr : ntr = 0 := by rcases ntr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hnb
  subst hctr; subst hntr
  simp at hf0 hfmax hi0 himax ht0 htmax hc0 hcmax
  simp [Erlang.erlang.«byte_size/1»] at hcsz hlen
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  obtain ⟨rtn, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨rcn, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
  rcases cbytes with ⟨⟨cb⟩⟩
  rcases nbytes with ⟨⟨nb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  have hrt_lt : rtn < 2 ^ 16 := by omega
  have hrc_lt : rcn < 2 ^ 16 := by omega
  have hbody_lt : 13 + nb.length < 2 ^ 32 := by simp [ByteArray.size] at hlen; omega
  let qTail : List UInt8 := u16BeBytes rtn ++ u16BeBytes rcn
  let body : List UInt8 := u32BeBytes fn ++ u32BeBytes in_ ++ nb ++ (0 : UInt8) :: qTail
  have hbody_len : body.length = 13 + nb.length := by simp [body, qTail, u32BeBytes, u16BeBytes]; omega
  change Elixir.Zeroconf.Bonjour.Wire.Frame.«nul_free?/1» (bin nb) = .ok Lynx.Term.true at hnnf
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
        (.tuple #[.atom "query", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "name", bin nb),
          (.atom "rr_type", .integer rtn), (.atom "rr_class", .integer rcn)]]) =
      .ok (.tuple #[.atom "ok", .integer 8, bin body]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1», is_binary_bin,
      hfmax, himax, htmax, hcmax, hnnf,
      integerSegment_u32_big, integerSegment_u16_big, integerSegment_zero_byte,
      binarySegment_all_bin, append_bin, Except.bind, body, qTail, List.append_assoc]
  have hwrap := wrap_frame_bytes 8 4 0 cb body (by decide) (by decide) (by decide) hclen (by omega)
  have henc := encode_request_noerrsd_of_payload _ _ _ (.integer 0) _ _ henc_payload hwrap
  have htake := header_take_wrapped 8 4 0 cb body (by decide) (by decide) (by decide) hclen (by omega)
  let s1 : List UInt8 := u32BeBytes in_ ++ nb ++ (0 : UInt8) :: qTail
  let s2 : List UInt8 := nb ++ (0 : UInt8) :: qTail
  have hmi_f : Lynx.Term.Bitstring.matchInteger (bin body) (.integer 32) 1 Bool.false Bool.false =
      some (.integer fn, bin s1) := by
    rw [show body = u32BeBytes fn ++ s1 by simp [body, s1, List.append_assoc]]
    exact match_u32_big fn s1 hf_lt
  have hmi_i : Lynx.Term.Bitstring.matchInteger (bin s1) (.integer 32) 1 Bool.false Bool.false =
      some (.integer in_, bin s2) := by
    rw [show s1 = u32BeBytes in_ ++ s2 by simp [s1, s2, List.append_assoc]]
    exact match_u32_big in_ s2 hi_lt
  have hcs := take_cstring_nul_free nb qTail hnnf
  have hmi_rt := match_u16_big rtn (u16BeBytes rcn) hrt_lt
  have hmi_rc : Lynx.Term.Bitstring.matchInteger (bin (u16BeBytes rcn)) (.integer 16) 1 Bool.false Bool.false =
      some (.integer rcn, bin []) := by
    simpa [List.append_nil] using match_u16_big rcn [] hrc_lt
  have hdec_req :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2» (.integer 8) (bin body) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "query", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_), (.atom "name", bin nb),
          (.atom "rr_type", .integer rtn), (.atom "rr_class", .integer rcn)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2»,
      hmi_f, hmi_i, matchTail_aligned, Lynx.Term.Bitstring.extract, s2, hcs, qTail, hmi_rt, hmi_rc]
  have hdec_frame := decode_frame_req _ body 4 8 cb 0 _ (by omega) htake hdec_req
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«query_request_roundtrip_and_datalen:ensures/6»
      (bin cb) (.integer fn) (.integer in_) (bin nb) (.integer rtn) (.integer rcn) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«query_request_roundtrip_and_datalen:ensures/6»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, hdec_frame]
  simp [Lynx.Term.getMapKeys, byte_size_bin]

-- 8. enumeration (op 4)

theorem enumeration_request_roundtrip_and_datalen (ctx flags ifi : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«enumeration_request_roundtrip_and_datalen:requires/3»
        ctx flags ifi = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«enumeration_request_roundtrip_and_datalen:ensures/3»
        ctx flags ifi = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«enumeration_request_roundtrip_and_datalen:requires/3»] at requires
  rcases requires with ⟨⟨⟨⟨⟨⟨⟨hcb, hcsz⟩, hf⟩, hf0⟩, hfmax⟩, hi⟩, hi0⟩, himax⟩
  cases ctx <;> simp [Erlang.erlang.«is_binary/1»] at hcb
  cases flags <;> simp [Erlang.erlang.«is_integer/1»] at hf
  cases ifi <;> simp [Erlang.erlang.«is_integer/1»] at hi
  rename_i cbytes ctr cv f ifv
  have hctr : ctr = 0 := by rcases ctr with ⟨t, _⟩; cases t with | zero => rfl | succ _ => simp at hcb
  subst hctr
  simp at hf0 hfmax hi0 himax
  simp [Erlang.erlang.«byte_size/1»] at hcsz
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le hf0
  obtain ⟨in_, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  rcases cbytes with ⟨⟨cb⟩⟩
  have hclen : cb.length = 8 := by simp [ByteArray.size] at hcsz; omega
  have hf_lt : fn < 2 ^ 32 := by omega
  have hi_lt : in_ < 2 ^ 32 := by omega
  let body : List UInt8 := u32BeBytes fn ++ u32BeBytes in_
  have hbody_len : body.length = 8 := by simp [body, u32BeBytes]
  have henc_payload :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»
        (.tuple #[.atom "enumeration", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_)]]) =
      .ok (.tuple #[.atom "ok", .integer 4, bin body]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request_payload/1»,
      Lynx.Term.getMapKeys, Erlang.erlang.«is_integer/1»,
      hfmax, himax, integerSegment_u32_big, append_bin, Except.bind, body]
  have hwrap := wrap_frame_bytes 4 4 0 cb body (by decide) (by decide) (by decide) hclen (by omega)
  have henc := encode_request_noerrsd_of_payload _ _ _ (.integer 0) _ _ henc_payload hwrap
  have htake := header_take_wrapped 4 4 0 cb body (by decide) (by decide) (by decide) hclen (by omega)
  have hmi_f := match_u32_big fn (u32BeBytes in_) hf_lt
  have hmi_i : Lynx.Term.Bitstring.matchInteger (bin (u32BeBytes in_)) (.integer 32) 1 Bool.false Bool.false =
      some (.integer in_, bin []) := by
    simpa [List.append_nil] using match_u32_big in_ [] hi_lt
  have hdec_req :
      Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2» (.integer 4) (bin body) =
      .ok (.tuple #[.atom "ok",
        .tuple #[.atom "enumeration", .map [(.atom "flags", .integer fn),
          (.atom "interface_index", .integer in_)]]]) := by
    simp [Elixir.Zeroconf.Bonjour.Wire.Frame.«decode_request_payload/2»,
      body, hmi_f, hmi_i, matchTail_aligned, Lynx.Term.Bitstring.extract]
  have hdec_frame := decode_frame_req _ body 4 4 cb 0 _ (by omega) htake hdec_req
  change Elixir.Zeroconf.Bonjour.WireLawsTest.«enumeration_request_roundtrip_and_datalen:ensures/3»
      (bin cb) (.integer fn) (.integer in_) = .ok Lynx.Term.true
  simp only [Elixir.Zeroconf.Bonjour.WireLawsTest.«enumeration_request_roundtrip_and_datalen:ensures/3»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    pure, Except.pure, bind, Except.bind, henc, htake, hdec_frame]
  simp [Lynx.Term.getMapKeys, byte_size_bin, hbody_len]

-- 9 & 10. IPC flag invariants

theorem rejects_noreply_combined_with_noerrsd (ctx reg_index ipc_flags req_flags : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«rejects_noreply_combined_with_noerrsd:requires/4»
        ctx reg_index ipc_flags req_flags = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«rejects_noreply_combined_with_noerrsd:ensures/4»
        ctx reg_index ipc_flags req_flags = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«rejects_noreply_combined_with_noerrsd:requires/4»] at requires
  rcases requires with ⟨⟨⟨⟨hi, h0⟩, hmax⟩, hb1⟩, hb4⟩
  cases ipc_flags <;> simp [Erlang.erlang.«is_integer/1»] at hi
  rename_i f
  simp at h0 hmax
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hb1_eval : Erlang.erlang.«band/2» (.integer fn) (.integer 1) = .ok (.integer ((fn &&& 1 : Nat) : Int)) := by
    simp [Erlang.erlang.«band/2»]
  have hb4_eval : Erlang.erlang.«band/2» (.integer fn) (.integer 4) = .ok (.integer ((fn &&& 4 : Nat) : Int)) := by
    simp [Erlang.erlang.«band/2»]
  rw [hb1_eval] at hb1
  rw [hb4_eval] at hb4
  simp at hb1 hb4
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«rejects_noreply_combined_with_noerrsd:ensures/4»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/4»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«validate_ipc_flags/2»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noreply/0»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    Erlang.erlang.«is_integer/1», hmax, hb1_eval, hb4_eval, hb1, hb4]
  rfl

theorem rejects_ctrl_path_with_noerrsd (ctx reg_index ipc_flags ctrl_path req_flags : Lynx.Term)
    (requires :
      Elixir.Zeroconf.Bonjour.WireLawsTest.«rejects_ctrl_path_with_noerrsd:requires/5»
        ctx reg_index ipc_flags ctrl_path req_flags = .ok Lynx.Term.true) :
    Elixir.Zeroconf.Bonjour.WireLawsTest.«rejects_ctrl_path_with_noerrsd:ensures/5»
        ctx reg_index ipc_flags ctrl_path req_flags = .ok Lynx.Term.true := by
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«rejects_ctrl_path_with_noerrsd:requires/5»] at requires
  rcases requires with ⟨⟨⟨⟨⟨hi, h0⟩, hmax⟩, hb1⟩, hb4⟩, hcp⟩
  cases ipc_flags <;> simp [Erlang.erlang.«is_integer/1»] at hi
  cases ctrl_path <;> simp [Erlang.erlang.«is_binary/1»] at hcp
  rename_i f bytes tr valid
  simp at h0 hmax
  obtain ⟨fn, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hb1_eval : Erlang.erlang.«band/2» (.integer fn) (.integer 1) = .ok (.integer ((fn &&& 1 : Nat) : Int)) := by
    simp [Erlang.erlang.«band/2»]
  have hb4_eval : Erlang.erlang.«band/2» (.integer fn) (.integer 4) = .ok (.integer ((fn &&& 4 : Nat) : Int)) := by
    simp [Erlang.erlang.«band/2»]
  rw [hb1_eval] at hb1
  rw [hb4_eval] at hb4
  simp at hb1 hb4
  simp [Elixir.Zeroconf.Bonjour.WireLawsTest.«rejects_ctrl_path_with_noerrsd:ensures/5»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«encode_request/5»,
    Elixir.Zeroconf.Bonjour.Wire.Frame.«validate_ipc_flags/2»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noreply/0»,
    Elixir.Zeroconf.Bonjour.Wire.Header.«ipc_flag_noerrsd/0»,
    Erlang.erlang.«is_integer/1», hmax, hb1_eval, hb4_eval, hb1, hb4]
  rfl

end FrameRequestProofs

.section .rodata
.globl rt_stencils, rt_stencils_size
rt_stencils:
    .incbin "stencils.bin"
rt_stencils_end:
.balign 4
rt_stencils_size:
    .long rt_stencils_end - rt_stencils
.section .note.GNU-stack,"",@progbits
